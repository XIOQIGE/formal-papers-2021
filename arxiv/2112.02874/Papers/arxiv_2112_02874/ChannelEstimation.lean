module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ghermezcheshmeh, Vahid Jamali,
   Haris Gacanin, Nikola Zlatanov, "Parametric Channel Estimation for LoS Dominated Holographic
   Massive MIMO Systems", arXiv:2112.02874 (v2), https://arxiv.org/abs/2112.02874. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02874.FarField

/-!
# Five-Pilot Noiseless Channel Estimation and Remark 2 Null Avoidance

Formalizes Section 4.1 (Equations (29)–(40) and Remark 2) of arXiv:2112.02874v2.

## Main declarations

* `Papers.«arxiv-2112.02874».noiselessPilot`: received noiseless pilot signal `y(β₁, β₂)`
  (Equations (29)–(32)).
* `Papers.«arxiv-2112.02874».pilotMag_ratio_shift_x`,
  `Papers.«arxiv-2112.02874».pilotMag_ratio_shift_y`: pilot amplitude ratio identities
  (Equations (33)–(34)) for step sizes satisfying `K_x v ∈ ℕ₊` and `K_y w ∈ ℕ₊`.
* `Papers.«arxiv-2112.02874».candPos1`, `Papers.«arxiv-2112.02874».candNeg1`,
  `Papers.«arxiv-2112.02874».candPos2`, `Papers.«arxiv-2112.02874».candNeg2`,
  `Papers.«arxiv-2112.02874».minGapAvg`: closed-form candidate roots and minimum-gap pairing
  rule (Equations (35)–(40)).
* `Papers.«arxiv-2112.02874».noiseless_recover_alpha1`,
  `Papers.«arxiv-2112.02874».noiseless_recover_alpha2_repaired`,
  `Papers.«arxiv-2112.02874».noiseless_five_pilot_recovery`: exact five-pilot recovery theorems.
* `Papers.«arxiv-2112.02874».literal_eq39_fails_to_recover_alpha2`: concrete counterexample
  refuting the printed `+w` denominator in Equation (39) (`main.tex:588`).
* `Papers.«arxiv-2112.02874».noiselessPilot_eq_zero_iff`,
  `Papers.«arxiv-2112.02874».abs_sin_half_bin_shift_eq_one`: Remark 2 null characterization
  (`q ≥ 1`) and half-bin shift away from nulls (`main.tex:597`).

## Source correspondence

* `main.tex:536-567` (Eq. (29)–(34)): `noiselessPilot`, `norm_noiselessPilot_eq`,
  `pilotMag_ratio_shift_x`, `pilotMag_ratio_shift_y`
* `main.tex:569-595` (Eq. (35)–(40)): `candPos1`, `candNeg1`, `candPos2`, `candNeg2`,
  `minGapAvg`, `noiseless_recover_alpha1`, `noiseless_recover_alpha2_repaired`,
  `literal_eq39_fails_to_recover_alpha2`, `noiseless_five_pilot_recovery`
* `main.tex:597` (Remark 2): `noiselessPilot_eq_zero_iff`, `abs_sin_half_bin_shift_eq_one`

## Formalization notes

* Equation (39) (`main.tex:588`) prints `-|y(β̂₁, β̂₂ + w)| ± |y(β̂₁, β̂₂)|` in the denominator
  of `α₂^{(3)/(4)}`, using `+w` instead of `-w`. `literal_eq39_fails_to_recover_alpha2` shows
  that this printed formula fails to recover `α₂` under valid hypotheses, while
  `noiseless_recover_alpha2_repaired` proves exact recovery with `-w`.
* `main.tex:564` claims `sin(K_x π (α₁ - β̂₁ - v)) = sin(K_x π (α₁ - β̂₁))` for `K_x v ∈ ℕ`;
  odd `K_x v` negates the sine, though the magnitude identity `abs_sin_sub_nat_mul_pi` required in
  Equation (34) holds unconditionally.
* Remark 2 (`main.tex:597`) writes `q ∈ ℕ`, whereas `q = 0` gives the main peak `sinc(0) = 1`;
  the nulls are precisely `q ∈ ℕ` with `1 ≤ q`.
-/

public section

namespace Papers.arxiv_2112_02874

open scoped NNReal

/-! ### 1. Noiseless Pilot Signal and Step-Shift Sine/Sinc Identities (Eq. (29)–(34)) -/

/-- Equation (29) of the paper: received noiseless pilot signal
`y(β₁, β₂) = √P_p G^{(ff)}(β₁, β₂)` using the continuous-aperture far-field sinc channel. -/
noncomputable def noiselessPilot (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0)
    (d0 a1 a2 b1 b2 : ℝ) : ℂ :=
  ((√Pp : ℝ) : ℂ) * farFieldSincChannel g F d0 a1 a2 b1 b2

theorem noiselessPilot_def (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) :
    noiselessPilot g Pp F d0 a1 a2 b1 b2 =
      ((√Pp : ℝ) : ℂ) * farFieldSincChannel g F d0 a1 a2 b1 b2 := by rfl

lemma k0_mul_lx_div_two_eq {g : LisbtArray} {Kx : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam) :
    g.k0 * g.lx / 2 = (Kx : ℝ) * Real.pi := by
  rw [LisbtArray.k0_def, hLx]
  have hlam : g.lam ≠ 0 := g.hlam.ne'
  field_simp [hlam]

lemma k0_mul_ly_div_two_eq {g : LisbtArray} {Ky : ℕ} (hLy : g.ly = (Ky : ℝ) * g.lam) :
    g.k0 * g.ly / 2 = (Ky : ℝ) * Real.pi := by
  rw [LisbtArray.k0_def, hLy]
  have hlam : g.lam ≠ 0 := g.hlam.ne'
  field_simp [hlam]

/-- Equations (30)–(32) of the paper: magnitude of the noiseless received pilot signal when
`L_x = K_x λ` and `L_y = K_y λ`. -/
theorem norm_noiselessPilot_eq (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) (a1 a2 b1 b2 : ℝ) :
    ‖noiselessPilot g Pp F d0 a1 a2 b1 b2‖ =
      √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1))| *
        |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2))| := by
  rw [noiselessPilot_def, Complex.norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_farFieldSincChannel_eq g F hd0, k0_mul_lx_div_two_eq hLx, k0_mul_ly_div_two_eq hLy]
  ring

private lemma sin_sub_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.sin (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.sin x := by
  have hcast : x - (n : ℝ) * Real.pi = x + (((-(n : ℤ)) : ℤ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [hcast, Real.sin_add_int_mul_pi]
  have hneg : ((-1 : ℝ) ^ (-(n : ℤ))) = (-1 : ℝ) ^ n := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  rw [hneg, mul_comm]

/-- Magnitude periodicity needed for Equation (34): `|sin(x - n π)| = |sin x|` for `n : ℕ`. -/
lemma abs_sin_sub_nat_mul_pi (x : ℝ) (n : ℕ) :
    |Real.sin (x - (n : ℝ) * Real.pi)| = |Real.sin x| := by
  rw [sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Discrepancy note on `main.tex:564`: odd integer multiples of `π` flip the sign of `sin`. -/
theorem sin_sub_nat_mul_pi_discrepancy :
    Real.sin (Real.pi / 2 - (1 : ℕ) * Real.pi) ≠ Real.sin (Real.pi / 2) := by
  rw [sin_sub_nat_mul_pi, pow_one, Real.sin_pi_div_two]
  norm_num

private lemma abs_sinc_sub_nat_ratio {Kx n : ℕ} {v u : ℝ}
    (hKv : (Kx : ℝ) * v = n) (hs : Real.sin ((Kx : ℝ) * Real.pi * u) ≠ 0) :
    |Real.sinc ((Kx : ℝ) * Real.pi * u)| / |Real.sinc ((Kx : ℝ) * Real.pi * (u - v))| =
      |u - v| / |u| := by
  have hKx_pos : (0 : ℝ) < Kx := by
    by_contra hle
    have h0 : (Kx : ℝ) = 0 := by
      have : Kx = 0 := by
        by_contra hne
        have : (0 : ℝ) < Kx := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
        exact hle this
      simp [this]
    rw [h0, zero_mul, zero_mul, Real.sin_zero] at hs
    exact hs rfl
  have hu_ne : u ≠ 0 := by
    intro hu
    rw [hu, mul_zero, Real.sin_zero] at hs
    exact hs rfl
  have harg1 : (Kx : ℝ) * Real.pi * u ≠ 0 :=
    mul_ne_zero (mul_ne_zero hKx_pos.ne' Real.pi_ne_zero) hu_ne
  have hshift : (Kx : ℝ) * Real.pi * (u - v) = (Kx : ℝ) * Real.pi * u - (n : ℝ) * Real.pi := by
    calc
      (Kx : ℝ) * Real.pi * (u - v) = (Kx : ℝ) * Real.pi * u - ((Kx : ℝ) * v) * Real.pi := by ring
      _ = (Kx : ℝ) * Real.pi * u - (n : ℝ) * Real.pi := by rw [hKv]
  have hs2 : Real.sin ((Kx : ℝ) * Real.pi * (u - v)) ≠ 0 := by
    intro h0
    rw [hshift] at h0
    have ha : |Real.sin ((Kx : ℝ) * Real.pi * u)| = 0 := by
      rw [← abs_sin_sub_nat_mul_pi ((Kx : ℝ) * Real.pi * u) n, h0, abs_zero]
    exact hs (abs_eq_zero.mp ha)
  have huv_ne : u - v ≠ 0 := by
    intro huv
    rw [huv, mul_zero, Real.sin_zero] at hs2
    exact hs2 rfl
  have harg2 : (Kx : ℝ) * Real.pi * (u - v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hKx_pos.ne' Real.pi_ne_zero) huv_ne
  rw [Real.sinc_of_ne_zero harg1, Real.sinc_of_ne_zero harg2, hshift, abs_div, abs_div,
    abs_sin_sub_nat_mul_pi]
  have hkpi : (0 : ℝ) < (Kx : ℝ) * Real.pi := mul_pos hKx_pos Real.pi_pos
  have hsin_pos : 0 < |Real.sin ((Kx : ℝ) * Real.pi * u)| := abs_pos.mpr hs
  have hu_pos : 0 < |u| := abs_pos.mpr hu_ne
  have huv_pos : 0 < |u - v| := abs_pos.mpr huv_ne
  have h1 : |((Kx : ℝ) * Real.pi * u)| = ((Kx : ℝ) * Real.pi) * |u| := by
    rw [abs_mul, abs_of_pos hkpi]
  have h2 : |((Kx : ℝ) * Real.pi * u - (n : ℝ) * Real.pi)| = ((Kx : ℝ) * Real.pi) * |u - v| := by
    rw [← hshift, abs_mul, abs_of_pos hkpi]
  rw [h1, h2]
  field_simp [hsin_pos.ne', hkpi.ne', hu_pos.ne', huv_pos.ne']

private lemma abs_sinc_add_nat_ratio {K n : ℕ} {step u : ℝ}
    (hKstep : (K : ℝ) * step = n) (hs : Real.sin ((K : ℝ) * Real.pi * u) ≠ 0) :
    |Real.sinc ((K : ℝ) * Real.pi * u)| / |Real.sinc ((K : ℝ) * Real.pi * (u + step))| =
      |u + step| / |u| := by
  have hratio := abs_sinc_sub_nat_ratio hKstep (u := -u) (by
    rw [mul_neg, Real.sin_neg]
    exact neg_ne_zero.mpr hs)
  rw [mul_neg, Real.sinc_neg, abs_neg,
    show (K : ℝ) * Real.pi * (-u - step) = -((K : ℝ) * Real.pi * (u + step)) by ring,
    Real.sinc_neg, show -u - step = -(u + step) by ring, abs_neg] at hratio
  exact hratio

private lemma pilot_prefactor_ne_zero (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0}
    (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {s : ℝ} (hs : s ≠ 0) :
    √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) * |s| ≠ 0 := by
  have hF' : (0 : ℝ) < F := hF
  have hlam := g.hlam
  have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
  have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
  have hs' : 0 < |s| := abs_pos.mpr hs
  positivity

private lemma pilotMag_ratio_x_eq (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0}
    (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) (a1 a2 b1 b1' bh2 : ℝ)
    (hy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 b1 bh2‖ / ‖noiselessPilot g Pp F d0 a1 a2 b1' bh2‖ =
      |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1))| /
        |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1'))| := by
  rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy, norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
  have hC := pilot_prefactor_ne_zero g hPp hF hd0 hy
  have hmul : ∀ t : ℝ,
      √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc t| * |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))| =
        (√Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
          |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))|) * |Real.sinc t| := fun _ ↦ by ring
  rw [hmul, hmul, mul_div_mul_left _ _ hC]

private lemma pilotMag_ratio_y_eq (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0}
    (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) (a1 a2 bh1 b2 b2' : ℝ)
    (hx : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 bh1 b2‖ / ‖noiselessPilot g Pp F d0 a1 a2 bh1 b2'‖ =
      |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2))| /
        |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2'))| := by
  rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy, norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
  have hC := pilot_prefactor_ne_zero g hPp hF hd0 hx
  have hmul : ∀ t : ℝ,
      √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))| * |Real.sinc t| =
        (√Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
          |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))|) * |Real.sinc t| := fun _ ↦ by ring
  rw [hmul, hmul, mul_div_mul_left _ _ hC]

/-- Equations (33)–(34) of the paper (positive `x`-shift `+v`):
`|y(β̂₁, β̂₂)| / |y(β̂₁ + v, β̂₂)| = |α₁ - β̂₁ - v| / |α₁ - β̂₁|`. -/
theorem pilotMag_ratio_shift_x (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) {v a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = n)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖ =
      |a1 - bh1 - v| / |a1 - bh1| := by
  rw [pilotMag_ratio_x_eq g hPp hF hd0 hLx hLy a1 a2 bh1 (bh1 + v) bh2 hy,
    show a1 - (bh1 + v) = a1 - bh1 - v by ring]
  exact abs_sinc_sub_nat_ratio hKv hx

/-- Equations (33)–(34) of the paper (negative `x`-shift `-v`):
`|y(β̂₁, β̂₂)| / |y(β̂₁ - v, β̂₂)| = |α₁ - β̂₁ + v| / |α₁ - β̂₁|`. -/
theorem pilotMag_ratio_shift_x_neg (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) {v a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = n)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖ =
      |a1 - bh1 + v| / |a1 - bh1| := by
  rw [pilotMag_ratio_x_eq g hPp hF hd0 hLx hLy a1 a2 bh1 (bh1 - v) bh2 hy,
    show a1 - (bh1 - v) = a1 - bh1 + v by ring]
  exact abs_sinc_add_nat_ratio hKv hx

/-- Positive `y`-shift `+w` amplitude ratio identity for `α₂`. -/
theorem pilotMag_ratio_shift_y (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) {w a1 a2 bh1 bh2 : ℝ} (hKw : (Ky : ℝ) * w = n)
    (hx : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 + w)‖ =
      |a2 - bh2 - w| / |a2 - bh2| := by
  rw [pilotMag_ratio_y_eq g hPp hF hd0 hLx hLy a1 a2 bh1 bh2 (bh2 + w) hx,
    show a2 - (bh2 + w) = a2 - bh2 - w by ring]
  exact abs_sinc_sub_nat_ratio hKw hy

/-- Negative `y`-shift `-w` amplitude ratio identity for `α₂`. -/
theorem pilotMag_ratio_shift_y_neg (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) {w a1 a2 bh1 bh2 : ℝ} (hKw : (Ky : ℝ) * w = n)
    (hx : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 - w)‖ =
      |a2 - bh2 + w| / |a2 - bh2| := by
  rw [pilotMag_ratio_y_eq g hPp hF hd0 hLx hLy a1 a2 bh1 bh2 (bh2 - w) hx,
    show a2 - (bh2 - w) = a2 - bh2 + w by ring]
  exact abs_sinc_add_nat_ratio hKw hy

/-! ### 2. Candidate Roots, Minimum-Gap Pairing, and Five-Pilot Recovery (Eq. (35)–(40)) -/

/-- First positive-shift candidate root (`α^{(1)}` in Equations (35), (38), (42), (45)). -/
noncomputable def candPos1 (bh step yPlus y0 : ℝ) : ℝ :=
  bh + yPlus / (yPlus + y0) * step

/-- Second positive-shift candidate root (`α^{(2)}` in Equations (35), (38), (42), (45)). -/
noncomputable def candNeg1 (bh step yPlus y0 : ℝ) : ℝ :=
  bh + yPlus / (yPlus - y0) * step

/-- First negative-shift candidate root (`α^{(3)}` in Equations (36), (43), (46), and
repaired (39)). -/
noncomputable def candPos2 (bh step yMinus y0 : ℝ) : ℝ :=
  bh + yMinus / (-yMinus + y0) * step

/-- Second negative-shift candidate root (`α^{(4)}` in Equations (36), (43), (46), and repaired
(39)). -/
noncomputable def candNeg2 (bh step yMinus y0 : ℝ) : ℝ :=
  bh + yMinus / (-yMinus - y0) * step

/-- Literal printed Equation (39) `+` branch (`main.tex:588`) erroneously putting
`|y(β̂₁, β̂₂ + w)|` in the denominator. -/
noncomputable def cand2LiteralPos (bh step yPlus yMinus y0 : ℝ) : ℝ :=
  bh + yMinus / (-yPlus + y0) * step

/-- Literal printed Equation (39) `-` branch (`main.tex:588`) erroneously putting
`|y(β̂₁, β̂₂ + w)|` in the denominator. -/
noncomputable def cand2LiteralNeg (bh step yPlus yMinus y0 : ℝ) : ℝ :=
  bh + yMinus / (-yPlus - y0) * step

/-- Average of the minimum-distance pair among `{(c1, c3), (c1, c4), (c2, c3), (c2, c4)}`
(Equations (37), (40), (44), (47)). -/
noncomputable def minGapAvg (c1 c2 c3 c4 : ℝ) : ℝ :=
  let d13 := |c1 - c3|
  let d14 := |c1 - c4|
  let d23 := |c2 - c3|
  let d24 := |c2 - c4|
  if d13 ≤ d14 ∧ d13 ≤ d23 ∧ d13 ≤ d24 then (c1 + c3) / 2
  else if d14 ≤ d23 ∧ d14 ≤ d24 then (c1 + c4) / 2
  else if d23 ≤ d24 then (c2 + c3) / 2
  else (c2 + c4) / 2

theorem candPos1_def (bh step yPlus y0 : ℝ) :
    candPos1 bh step yPlus y0 = bh + yPlus / (yPlus + y0) * step := by rfl

theorem candNeg1_def (bh step yPlus y0 : ℝ) :
    candNeg1 bh step yPlus y0 = bh + yPlus / (yPlus - y0) * step := by rfl

theorem candPos2_def (bh step yMinus y0 : ℝ) :
    candPos2 bh step yMinus y0 = bh + yMinus / (-yMinus + y0) * step := by rfl

theorem candNeg2_def (bh step yMinus y0 : ℝ) :
    candNeg2 bh step yMinus y0 = bh + yMinus / (-yMinus - y0) * step := by rfl

theorem cand2LiteralPos_def (bh step yPlus yMinus y0 : ℝ) :
    cand2LiteralPos bh step yPlus yMinus y0 = bh + yMinus / (-yPlus + y0) * step := by rfl

theorem cand2LiteralNeg_def (bh step yPlus yMinus y0 : ℝ) :
    cand2LiteralNeg bh step yPlus yMinus y0 = bh + yMinus / (-yPlus - y0) * step := by rfl

theorem minGapAvg_def (c1 c2 c3 c4 : ℝ) :
    minGapAvg c1 c2 c3 c4 =
      (if |c1 - c3| ≤ |c1 - c4| ∧ |c1 - c3| ≤ |c2 - c3| ∧ |c1 - c3| ≤ |c2 - c4| then (c1 + c3) / 2
      else if |c1 - c4| ≤ |c2 - c3| ∧ |c1 - c4| ≤ |c2 - c4| then (c1 + c4) / 2
      else if |c2 - c3| ≤ |c2 - c4| then (c2 + c3) / 2
      else (c2 + c4) / 2) := by rfl

lemma minGapAvg_self (x : ℝ) : minGapAvg x x x x = x := by
  rw [minGapAvg_def]
  simp

lemma minGapAvg_eq_of_unique (c1 c2 c3 c4 x : ℝ)
    (hL : c1 = x ∨ c2 = x) (hR : c3 = x ∨ c4 = x)
    (h13 : c1 = c3 → c1 = x) (h14 : c1 = c4 → c1 = x)
    (h23 : c2 = c3 → c2 = x) (h24 : c2 = c4 → c2 = x) :
    minGapAvg c1 c2 c3 c4 = x := by
  have hzero : |c1 - c3| = 0 ∨ |c1 - c4| = 0 ∨ |c2 - c3| = 0 ∨ |c2 - c4| = 0 := by
    rcases hL with rfl | rfl <;> rcases hR with rfl | rfl <;> simp
  have hle_zero : ∀ d : ℝ, d ≤ 0 → 0 ≤ d → d = 0 := fun d h1 h2 ↦ le_antisymm h1 h2
  rw [minGapAvg_def]
  split_ifs with h1 h2 h3
  · have hz : |c1 - c3| = 0 := by
      rcases hzero with hz | hz | hz | hz
      · exact hz
      · exact hle_zero _ (hz ▸ h1.1) (abs_nonneg _)
      · exact hle_zero _ (hz ▸ h1.2.1) (abs_nonneg _)
      · exact hle_zero _ (hz ▸ h1.2.2) (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have hx := h13 heq
    linarith
  · have hz : |c1 - c4| = 0 := by
      rcases hzero with hz | hz | hz | hz
      · exact False.elim (h1 ⟨by linarith [hz, abs_nonneg (c1 - c4)],
          by linarith [hz, abs_nonneg (c2 - c3)], by linarith [hz, abs_nonneg (c2 - c4)]⟩)
      · exact hz
      · exact hle_zero _ (hz ▸ h2.1) (abs_nonneg _)
      · exact hle_zero _ (hz ▸ h2.2) (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have hx := h14 heq
    linarith
  · have hz : |c2 - c3| = 0 := by
      rcases hzero with hz | hz | hz | hz
      · exact False.elim (h1 ⟨by linarith [hz, abs_nonneg (c1 - c4)],
          by linarith [hz, abs_nonneg (c2 - c3)], by linarith [hz, abs_nonneg (c2 - c4)]⟩)
      · exact False.elim (h2 ⟨by linarith [hz, abs_nonneg (c2 - c3)],
          by linarith [hz, abs_nonneg (c2 - c4)]⟩)
      · exact hz
      · exact hle_zero _ (hz ▸ h3) (abs_nonneg _)
    have heq := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have hx := h23 heq
    linarith
  · have hz : |c2 - c4| = 0 := by
      rcases hzero with hz | hz | hz | hz
      · exact False.elim (h1 ⟨by linarith [hz, abs_nonneg (c1 - c4)],
          by linarith [hz, abs_nonneg (c2 - c3)], by linarith [hz, abs_nonneg (c2 - c4)]⟩)
      · exact False.elim (h2 ⟨by linarith [hz, abs_nonneg (c2 - c3)],
          by linarith [hz, abs_nonneg (c2 - c4)]⟩)
      · exact False.elim (h3 (by linarith [hz, abs_nonneg (c2 - c4)]))
      · exact hz
    have heq := sub_eq_zero.mp (abs_eq_zero.mp hz)
    have hx := h24 heq
    linarith

private lemma candPos1_of_ratio {bh step y0 yPlus r s : ℝ} (hyP : yPlus ≠ 0)
    (hr : y0 / yPlus = r / s) (hs : s ≠ 0) (hden : r + s ≠ 0) :
    candPos1 bh step yPlus y0 = bh + s * step / (r + s) := by
  have hyr : y0 * s = yPlus * r := ((div_eq_div_iff hyP hs).mp hr).trans (mul_comm _ _)
  have hden0 : yPlus + y0 ≠ 0 := by
    intro h0
    have hmul : yPlus * (r + s) = 0 := calc
      yPlus * (r + s) = yPlus * r + yPlus * s := by ring
      _ = y0 * s + yPlus * s := by rw [hyr]
      _ = (yPlus + y0) * s := by ring
      _ = 0 := by rw [h0, zero_mul]
    exact mul_ne_zero hyP hden hmul
  rw [candPos1_def, div_mul_eq_mul_div]
  congr 1
  rw [div_eq_div_iff hden0 hden]
  calc
    (yPlus * step) * (r + s) = (yPlus * r + yPlus * s) * step := by ring
    _ = (y0 * s + yPlus * s) * step := by rw [hyr]
    _ = (s * step) * (yPlus + y0) := by ring

private lemma candNeg1_of_ratio {bh step y0 yPlus r s : ℝ} (hyP : yPlus ≠ 0)
    (hr : y0 / yPlus = r / s) (hs : s ≠ 0) (hden : s - r ≠ 0) :
    candNeg1 bh step yPlus y0 = bh + s * step / (s - r) := by
  have hyr : y0 * s = yPlus * r := ((div_eq_div_iff hyP hs).mp hr).trans (mul_comm _ _)
  have hden0 : yPlus - y0 ≠ 0 := by
    intro h0
    have hmul : yPlus * (s - r) = 0 := calc
      yPlus * (s - r) = yPlus * s - yPlus * r := by ring
      _ = yPlus * s - y0 * s := by rw [hyr]
      _ = (yPlus - y0) * s := by ring
      _ = 0 := by rw [h0, zero_mul]
    exact mul_ne_zero hyP hden hmul
  rw [candNeg1_def, div_mul_eq_mul_div]
  congr 1
  rw [div_eq_div_iff hden0 hden]
  calc
    (yPlus * step) * (s - r) = (yPlus * s - yPlus * r) * step := by ring
    _ = (yPlus * s - y0 * s) * step := by rw [hyr]
    _ = (s * step) * (yPlus - y0) := by ring

private lemma candPos2_of_ratio {bh step y0 yMinus r s : ℝ} (hyM : yMinus ≠ 0)
    (hr : y0 / yMinus = r / s) (hs : s ≠ 0) (hden : r - s ≠ 0) :
    candPos2 bh step yMinus y0 = bh + s * step / (r - s) := by
  have hyr : y0 * s = yMinus * r := ((div_eq_div_iff hyM hs).mp hr).trans (mul_comm _ _)
  have hden0 : -yMinus + y0 ≠ 0 := by
    intro h0
    have hmul : yMinus * (r - s) = 0 := calc
      yMinus * (r - s) = yMinus * r - yMinus * s := by ring
      _ = y0 * s - yMinus * s := by rw [hyr]
      _ = (-yMinus + y0) * s := by ring
      _ = 0 := by rw [h0, zero_mul]
    exact mul_ne_zero hyM hden hmul
  rw [candPos2_def, div_mul_eq_mul_div]
  congr 1
  rw [div_eq_div_iff hden0 hden]
  calc
    (yMinus * step) * (r - s) = (yMinus * r - yMinus * s) * step := by ring
    _ = (y0 * s - yMinus * s) * step := by rw [hyr]
    _ = (s * step) * (-yMinus + y0) := by ring

private lemma candNeg2_of_ratio {bh step y0 yMinus r s : ℝ} (hyM : yMinus ≠ 0)
    (hr : y0 / yMinus = r / s) (hs : s ≠ 0) (hden : r + s ≠ 0) :
    candNeg2 bh step yMinus y0 = bh - s * step / (r + s) := by
  have hyr : y0 * s = yMinus * r := ((div_eq_div_iff hyM hs).mp hr).trans (mul_comm _ _)
  have hden0 : -yMinus - y0 ≠ 0 := by
    intro h0
    have hmul : yMinus * (r + s) = 0 := calc
      yMinus * (r + s) = yMinus * r + yMinus * s := by ring
      _ = y0 * s + yMinus * s := by rw [hyr]
      _ = -((-yMinus - y0) * s) := by ring
      _ = 0 := by rw [h0, zero_mul, neg_zero]
    exact mul_ne_zero hyM hden hmul
  rw [candNeg2_def, sub_eq_add_neg bh _]
  congr 1
  rw [div_mul_eq_mul_div, ← neg_div, div_eq_div_iff hden0 hden]
  calc
    (yMinus * step) * (r + s) = (yMinus * r + yMinus * s) * step := by ring
    _ = (y0 * s + yMinus * s) * step := by rw [hyr]
    _ = -(s * step) * (-yMinus - y0) := by ring

private lemma recover_oneD_of_ratios {a bh step y0 yPlus yMinus : ℝ}
    (hstep : 0 < step) (hy0 : 0 < y0) (hyPlus : 0 < yPlus) (hyMinus : 0 < yMinus)
    (hrPlus : y0 / yPlus = |a - bh - step| / |a - bh|)
    (hrMinus : y0 / yMinus = |a - bh + step| / |a - bh|)
    (hmid1 : a - bh ≠ step / 2) (hmid2 : a - bh ≠ -(step / 2)) :
    minGapAvg (candPos1 bh step yPlus y0) (candNeg1 bh step yPlus y0)
      (candPos2 bh step yMinus y0) (candNeg2 bh step yMinus y0) = a := by
  set u : ℝ := a - bh
  have hu_ne : u ≠ 0 := by
    intro hu
    rw [hu, abs_zero, div_zero] at hrPlus
    exact (div_pos hy0 hyPlus).ne' hrPlus
  have hum_ne : u - step ≠ 0 := by
    intro hm
    rw [hm, abs_zero, zero_div] at hrPlus
    exact (div_pos hy0 hyPlus).ne' hrPlus
  have hup_ne : u + step ≠ 0 := by
    intro hp
    rw [hp, abs_zero, zero_div] at hrMinus
    exact (div_pos hy0 hyMinus).ne' hrMinus
  have ha_eq : a = bh + u := by dsimp only [u]; ring
  rw [ha_eq]
  rcases lt_trichotomy u 0 with hu_neg | hu0 | hu_pos
  · rcases lt_trichotomy u (-step) with hu_lt | _ | hu_gt
    · -- Case 4: u < -step
      have hrP' : y0 / yPlus = (step - u) / (-u) := by
        rwa [abs_of_neg hu_neg, abs_of_neg (by linarith), show -(u - step) = step - u by ring]
          at hrPlus
      have hrM' : y0 / yMinus = -(u + step) / (-u) := by
        rwa [abs_of_neg hu_neg, abs_of_neg (by linarith)] at hrMinus
      have hc1 : candPos1 bh step yPlus y0 = bh + (-u) * step / (step - 2 * u) := by
        rw [candPos1_of_ratio hyPlus.ne' hrP' (by linarith) (by linarith),
          show step - u + -u = step - 2 * u by ring]
      have hc2 : candNeg1 bh step yPlus y0 = bh + u := by
        rw [candNeg1_of_ratio hyPlus.ne' hrP' (by linarith) (by linarith),
          show -u - (step - u) = -step by ring, neg_mul, neg_div_neg_eq,
          mul_div_cancel_right₀ _ hstep.ne']
      have hc3 : candPos2 bh step yMinus y0 = bh + u := by
        rw [candPos2_of_ratio hyMinus.ne' hrM' (by linarith) (by linarith),
          show -(u + step) - -u = -step by ring, neg_mul, neg_div_neg_eq,
          mul_div_cancel_right₀ _ hstep.ne']
      have hc4 : candNeg2 bh step yMinus y0 = bh + (-u) * step / (2 * u + step) := by
        rw [candNeg2_of_ratio hyMinus.ne' hrM' (by linarith) (by linarith),
          show -(u + step) + -u = -(2 * u + step) by ring, div_neg, sub_neg_eq_add]
      have hgt0 : bh < candPos1 bh step yPlus y0 := by
        rw [hc1]
        have hpos : 0 < (-u) * step / (step - 2 * u) :=
          div_pos (mul_pos (by linarith) hstep) (by linarith)
        linarith
      have hlt0 : candNeg2 bh step yMinus y0 < bh := by
        rw [hc4]
        have hneg : (-u) * step / (2 * u + step) < 0 :=
          div_neg_of_pos_of_neg (mul_pos (by linarith) hstep) (by linarith)
        linarith
      have hlt_a : bh + u < candNeg2 bh step yMinus y0 := by
        rw [hc4]
        have hdiff : (-u) * step / (2 * u + step) - u = -2 * u * (u + step) / (2 * u + step) := by
          rw [div_sub' (by linarith)]
          congr 1
          ring
        have hpos : 0 < -2 * u * (u + step) / (2 * u + step) := by
          refine div_pos_of_neg_of_neg ?_ (by linarith)
          nlinarith
        linarith
      exact minGapAvg_eq_of_unique _ _ _ _ (bh + u) (Or.inr hc2) (Or.inl hc3)
        (fun h ↦ by linarith [hc3]) (fun h ↦ False.elim (by linarith))
        (fun _ ↦ hc2) (fun h ↦ False.elim (by linarith [hc2]))
    · exact False.elim (hup_ne (by linarith))
    · -- Case 3: -step < u < 0
      have hrP' : y0 / yPlus = (step - u) / (-u) := by
        rwa [abs_of_neg hu_neg, abs_of_neg (by linarith), show -(u - step) = step - u by ring]
          at hrPlus
      have hrM' : y0 / yMinus = (u + step) / (-u) := by
        rwa [abs_of_neg hu_neg, abs_of_pos (by linarith)] at hrMinus
      have h2us : 2 * u + step ≠ 0 := by intro h; exact hmid2 (by linarith)
      have hc1 : candPos1 bh step yPlus y0 = bh + (-u) * step / (step - 2 * u) := by
        rw [candPos1_of_ratio hyPlus.ne' hrP' (by linarith) (by linarith),
          show step - u + -u = step - 2 * u by ring]
      have hc2 : candNeg1 bh step yPlus y0 = bh + u := by
        rw [candNeg1_of_ratio hyPlus.ne' hrP' (by linarith) (by linarith),
          show -u - (step - u) = -step by ring, neg_mul, neg_div_neg_eq,
          mul_div_cancel_right₀ _ hstep.ne']
      have hc3 : candPos2 bh step yMinus y0 = bh + (-u) * step / (2 * u + step) := by
        rw [candPos2_of_ratio hyMinus.ne' hrM' (by linarith) (by intro h; exact h2us (by linarith)),
          show u + step - -u = 2 * u + step by ring]
      have hc4 : candNeg2 bh step yMinus y0 = bh + u := by
        rw [candNeg2_of_ratio hyMinus.ne' hrM' (by linarith) (by linarith),
          show u + step + -u = step by ring, neg_mul, neg_div,
          mul_div_cancel_right₀ _ hstep.ne', sub_neg_eq_add]
      have h14 : candPos1 bh step yPlus y0 ≠ candNeg2 bh step yMinus y0 := by
        rw [hc1, hc4]
        have hpos : 0 < (-u) * step / (step - 2 * u) :=
          div_pos (mul_pos (by linarith) hstep) (by linarith)
        linarith
      have h23 : candNeg1 bh step yPlus y0 ≠ candPos2 bh step yMinus y0 := by
        rw [hc2, hc3]
        intro h
        have hdiff : (-u) * step / (2 * u + step) - u = -2 * u * (u + step) / (2 * u + step) := by
          rw [div_sub' h2us]
          congr 1
          ring
        have hne : (-u) * step / (2 * u + step) - u ≠ 0 := by
          rw [hdiff]
          exact div_ne_zero (by nlinarith) h2us
        exact hne (by linarith)
      have h13 : candPos1 bh step yPlus y0 ≠ candPos2 bh step yMinus y0 := by
        rw [hc1, hc3]
        intro h
        have hdiff : (-u) * step / (step - 2 * u) - (-u) * step / (2 * u + step) =
            -(4 * u * u * step) / ((step - 2 * u) * (2 * u + step)) := by
          rw [div_sub_div _ _ (by linarith) h2us]
          congr 1
          ring
        have hne : (-u) * step / (step - 2 * u) - (-u) * step / (2 * u + step) ≠ 0 := by
          rw [hdiff]
          refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (by norm_num) hu_ne) hu_ne) hstep.ne')) (mul_ne_zero (by linarith) h2us)
        exact hne (by linarith)
      exact minGapAvg_eq_of_unique _ _ _ _ (bh + u) (Or.inr hc2) (Or.inr hc4)
        (fun h ↦ False.elim (h13 h)) (fun h ↦ False.elim (h14 h))
        (fun h ↦ False.elim (h23 h)) (fun _ ↦ hc2)
  · exact False.elim (hu_ne hu0)
  · rcases lt_trichotomy u step with hu_lt | _ | hu_gt
    · -- Case 2: 0 < u < step
      have hrP' : y0 / yPlus = (step - u) / u := by
        rwa [abs_of_pos hu_pos, abs_of_neg (by linarith), show -(u - step) = step - u by ring]
          at hrPlus
      have hrM' : y0 / yMinus = (u + step) / u := by
        rwa [abs_of_pos hu_pos, abs_of_pos (by linarith)] at hrMinus
      have h2us : 2 * u - step ≠ 0 := by intro h; exact hmid1 (by linarith)
      have hc1 : candPos1 bh step yPlus y0 = bh + u := by
        rw [candPos1_of_ratio hyPlus.ne' hrP' hu_pos.ne' (by linarith),
          show step - u + u = step by ring, mul_div_cancel_right₀ _ hstep.ne']
      have hc2 : candNeg1 bh step yPlus y0 = bh + u * step / (2 * u - step) := by
        rw [candNeg1_of_ratio hyPlus.ne' hrP' hu_pos.ne' (by
          intro h; exact h2us (by linarith)), show u - (step - u) = 2 * u - step by ring]
      have hc3 : candPos2 bh step yMinus y0 = bh + u := by
        rw [candPos2_of_ratio hyMinus.ne' hrM' hu_pos.ne' (by linarith),
          show u + step - u = step by ring, mul_div_cancel_right₀ _ hstep.ne']
      have hc4 : candNeg2 bh step yMinus y0 = bh - u * step / (2 * u + step) := by
        rw [candNeg2_of_ratio hyMinus.ne' hrM' hu_pos.ne' (by linarith),
          show u + step + u = 2 * u + step by ring]
      have h14 : candPos1 bh step yPlus y0 ≠ candNeg2 bh step yMinus y0 := by
        rw [hc1, hc4]
        have hpos : 0 < u * step / (2 * u + step) := div_pos (mul_pos hu_pos hstep) (by linarith)
        linarith
      have h23 : candNeg1 bh step yPlus y0 ≠ candPos2 bh step yMinus y0 := by
        rw [hc2, hc3]
        intro h
        have hdiff : u * step / (2 * u - step) - u = 2 * u * (step - u) / (2 * u - step) := by
          rw [div_sub' h2us]
          congr 1
          ring
        have hne : u * step / (2 * u - step) - u ≠ 0 := by
          rw [hdiff]
          exact div_ne_zero (by nlinarith) h2us
        exact hne (by linarith)
      have h24 : candNeg1 bh step yPlus y0 ≠ candNeg2 bh step yMinus y0 := by
        rw [hc2, hc4]
        intro h
        have hdiff : u * step / (2 * u - step) + u * step / (2 * u + step) =
            4 * u ^ 2 * step / ((2 * u - step) * (2 * u + step)) := by
          rw [div_add_div _ _ h2us (by linarith)]
          congr 1
          ring
        have hne : u * step / (2 * u - step) + u * step / (2 * u + step) ≠ 0 := by
          rw [hdiff]
          exact div_ne_zero (by positivity) (mul_ne_zero h2us (by linarith))
        exact hne (by linarith)
      exact minGapAvg_eq_of_unique _ _ _ _ (bh + u) (Or.inl hc1) (Or.inl hc3)
        (fun _ ↦ hc1) (fun h ↦ False.elim (h14 h))
        (fun h ↦ False.elim (h23 h)) (fun h ↦ False.elim (h24 h))
    · exact False.elim (hum_ne (by linarith))
    · -- Case 1: u > step
      have hrP' : y0 / yPlus = (u - step) / u := by
        rwa [abs_of_pos hu_pos, abs_of_pos (by linarith)] at hrPlus
      have hrM' : y0 / yMinus = (u + step) / u := by
        rwa [abs_of_pos hu_pos, abs_of_pos (by linarith)] at hrMinus
      have hc1 : candPos1 bh step yPlus y0 = bh + u * step / (2 * u - step) := by
        rw [candPos1_of_ratio hyPlus.ne' hrP' hu_pos.ne' (by linarith),
          show u - step + u = 2 * u - step by ring]
      have hc2 : candNeg1 bh step yPlus y0 = bh + u := by
        rw [candNeg1_of_ratio hyPlus.ne' hrP' hu_pos.ne' (by linarith),
          show u - (u - step) = step by ring, mul_div_cancel_right₀ _ hstep.ne']
      have hc3 : candPos2 bh step yMinus y0 = bh + u := by
        rw [candPos2_of_ratio hyMinus.ne' hrM' hu_pos.ne' (by linarith),
          show u + step - u = step by ring, mul_div_cancel_right₀ _ hstep.ne']
      have hc4 : candNeg2 bh step yMinus y0 = bh - u * step / (2 * u + step) := by
        rw [candNeg2_of_ratio hyMinus.ne' hrM' hu_pos.ne' (by linarith),
          show u + step + u = 2 * u + step by ring]
      have h1_lt : candPos1 bh step yPlus y0 < bh + u := by
        rw [hc1]
        have hdiff : u - u * step / (2 * u - step) = 2 * u * (u - step) / (2 * u - step) := by
          rw [sub_div' (by linarith)]
          congr 1
          ring
        have hpos : 0 < 2 * u * (u - step) / (2 * u - step) :=
          div_pos (by nlinarith) (by linarith)
        linarith
      have h1_gt : bh < candPos1 bh step yPlus y0 := by
        rw [hc1]
        have hpos : 0 < u * step / (2 * u - step) := div_pos (mul_pos hu_pos hstep) (by linarith)
        linarith
      have h4_lt : candNeg2 bh step yMinus y0 < bh := by
        rw [hc4]
        have hpos : 0 < u * step / (2 * u + step) := div_pos (mul_pos hu_pos hstep) (by linarith)
        linarith
      exact minGapAvg_eq_of_unique _ _ _ _ (bh + u) (Or.inr hc2) (Or.inl hc3)
        (fun h ↦ False.elim (by linarith [hc3])) (fun h ↦ False.elim (by linarith))
        (fun _ ↦ hc2) (fun h ↦ False.elim (by linarith [hc2]))

private lemma recover_oneD_exact {a bh step y0 : ℝ} (h0 : a = bh) :
    minGapAvg (candPos1 bh step 0 y0) (candNeg1 bh step 0 y0)
      (candPos2 bh step 0 y0) (candNeg2 bh step 0 y0) = a := by
  have hc1 : candPos1 bh step 0 y0 = a := by rw [candPos1_def, zero_div, zero_mul, add_zero, h0]
  have hc2 : candNeg1 bh step 0 y0 = a := by rw [candNeg1_def, zero_div, zero_mul, add_zero, h0]
  have hc3 : candPos2 bh step 0 y0 = a := by rw [candPos2_def, zero_div, zero_mul, add_zero, h0]
  have hc4 : candNeg2 bh step 0 y0 = a := by rw [candNeg2_def, zero_div, zero_mul, add_zero, h0]
  rw [hc1, hc2, hc3, hc4, minGapAvg_self]

/-- Equations (35)–(37) of the paper: exact noiseless 3-pilot recovery of `α₁` whenever `β̂₁` and
`β̂₂` avoid the sinc nulls (`sin(K_x π (α₁ - β̂₁)) ≠ 0`, `sinc(K_y π (α₂ - β̂₂)) ≠ 0`) and the
wrong-sign division-by-zero midpoints `α₁ - β̂₁ = ± v / 2`. -/
theorem noiseless_recover_alpha1 (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp) {F : ℝ≥0} (hF : 0 < F)
    {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hn : 0 < n) (hLx : g.lx = (Kx : ℝ) * g.lam)
    (hLy : g.ly = (Ky : ℝ) * g.lam) {v a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = n)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0)
    (hmid1 : a1 - bh1 ≠ v / 2) (hmid2 : a1 - bh1 ≠ -(v / 2)) :
    minGapAvg
      (candPos1 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candNeg1 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candPos2 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candNeg2 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖) = a1 := by
  have hKx_pos : (0 : ℝ) < Kx := by
    by_contra hle
    have h0 : (Kx : ℝ) = 0 := by
      have : Kx = 0 := by
        by_contra hne
        exact hle (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      simp [this]
    rw [h0, zero_mul, zero_mul, Real.sin_zero] at hx
    exact hx rfl
  have hv_pos : 0 < v := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  have hC_pos : 0 < √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
      |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))| := by
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
    have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
    have hsy : 0 < |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))| := abs_pos.mpr hy
    positivity
  have hsin_shift : ∀ s : ℤ, Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1 + (s : ℝ) * v)) ≠ 0 := by
    intro s h0
    have harg : (Kx : ℝ) * Real.pi * (a1 - bh1 + (s : ℝ) * v) =
        (Kx : ℝ) * Real.pi * (a1 - bh1) + ((s * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
      calc
        (Kx : ℝ) * Real.pi * (a1 - bh1 + (s : ℝ) * v)
            = (Kx : ℝ) * Real.pi * (a1 - bh1) + (s : ℝ) * ((Kx : ℝ) * v) * Real.pi := by ring
        _ = (Kx : ℝ) * Real.pi * (a1 - bh1) + ((s * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
            rw [hKv]
            push_cast
            ring
    rw [harg, Real.sin_add_int_mul_pi] at h0
    rcases mul_eq_zero.mp h0 with hpow0 | hsin0
    · exact absurd hpow0 (zpow_ne_zero _ (by norm_num))
    · exact hx hsin0
  have hsinc_pos : ∀ b1' : ℝ, Real.sin ((Kx : ℝ) * Real.pi * (a1 - b1')) ≠ 0 →
      0 < ‖noiselessPilot g Pp F d0 a1 a2 b1' bh2‖ := by
    intro b1' hs'
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Kx : ℝ) * Real.pi * (a1 - b1') ≠ 0 := by
      intro h0
      rw [h0, Real.sin_zero] at hs'
      exact hs' rfl
    have hsinc_ne : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1')) ≠ 0 := by
      rw [Real.sinc_of_ne_zero harg]
      exact div_ne_zero hs' harg
    have hmul : √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1'))| *
        |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))| =
        (√Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
          |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))|) *
          |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1'))| := by ring
    rw [hmul]
    exact mul_pos hC_pos (abs_pos.mpr hsinc_ne)
  have hy0 : 0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ := hsinc_pos bh1 hx
  have hyP : 0 < ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖ := by
    refine hsinc_pos (bh1 + v) ?_
    rw [show a1 - (bh1 + v) = a1 - bh1 + ((-1 : ℤ) : ℝ) * v by push_cast; ring]
    exact hsin_shift (-1)
  have hyM : 0 < ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖ := by
    refine hsinc_pos (bh1 - v) ?_
    rw [show a1 - (bh1 - v) = a1 - bh1 + ((1 : ℤ) : ℝ) * v by push_cast; ring]
    exact hsin_shift 1
  have hrP := pilotMag_ratio_shift_x g hPp hF hd0 hLx hLy hKv hx hy
  have hrM := pilotMag_ratio_shift_x_neg g hPp hF hd0 hLx hLy hKv hx hy
  exact recover_oneD_of_ratios hv_pos hy0 hyP hyM hrP hrM hmid1 hmid2

/-- Exact midpoint recovery for `α₁`: when `α₁ - β̂₁ = v / 2` (equivalently `|y₊| = |y₀|`),
the `+` branch `candPos1` equals `α₁` directly; when `α₁ - β̂₁ = -v / 2` (`|y₋| = |y₀|`), `candNeg2`
equals `α₁`. -/
theorem noiseless_recover_alpha1_midpoint (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ}
    (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = n)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0) :
    (a1 - bh1 = v / 2 →
      candPos1 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ = a1) ∧
    (a1 - bh1 = -(v / 2) →
      candNeg2 bh1 v ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ = a1) := by
  have hy0 : 0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
    have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
    have hKx_ne : (Kx : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul, Real.sin_zero] at hx
      exact hx rfl
    have hu_ne : a1 - bh1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Real.sin_zero] at hx
      exact hx rfl
    have harg : (Kx : ℝ) * Real.pi * (a1 - bh1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hKx_ne Real.pi_ne_zero) hu_ne
    have hsx : 0 < |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))| := by
      rw [Real.sinc_of_ne_zero harg]
      exact abs_pos.mpr (div_ne_zero hx harg)
    have hsy : 0 < |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2))| := abs_pos.mpr hy
    positivity
  constructor
  · intro hmid
    have hrP := pilotMag_ratio_shift_x g hPp hF hd0 hLx hLy hKv hx hy
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hmid
      rw [hmid, mul_zero, Real.sin_zero] at hx
      exact hx rfl
    have habs : |a1 - bh1 - v| / |a1 - bh1| = 1 := by
      rw [hmid, show v / 2 - v = -(v / 2) by ring, abs_neg, div_self (abs_ne_zero.mpr
        (div_ne_zero hv_ne two_ne_zero))]
    have hyP_ne : ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖ ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hrP
      linarith
    have hyEq : ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖ =
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ :=
      ((div_eq_one_iff_eq hyP_ne).mp (hrP.trans habs)).symm
    have hfrac : ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        (‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ +
          ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖) = 1 / 2 := by
      rw [div_eq_iff (by linarith)]
      ring
    rw [candPos1_def, hyEq, hfrac]
    linarith
  · intro hmid
    have hrM := pilotMag_ratio_shift_x_neg g hPp hF hd0 hLx hLy hKv hx hy
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, zero_div, neg_zero] at hmid
      rw [hmid, mul_zero, Real.sin_zero] at hx
      exact hx rfl
    have habs : |a1 - bh1 + v| / |a1 - bh1| = 1 := by
      rw [hmid, show -(v / 2) + v = v / 2 by ring, abs_neg, div_self (abs_ne_zero.mpr
        (div_ne_zero hv_ne two_ne_zero))]
    have hyM_ne : ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖ ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hrM
      linarith
    have hyEq : ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖ =
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ :=
      ((div_eq_one_iff_eq hyM_ne).mp (hrM.trans habs)).symm
    have hfrac : ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ /
        (-‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ -
          ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖) = -(1 / 2) := by
      rw [div_eq_iff (by linarith)]
      ring
    rw [candNeg2_def, hyEq, hfrac]
    linarith

/-- Fixed-point consistency of the five-pilot estimator when already evaluated at `(α₁, α₂)`:
under `0 < P_p`, `0 < F`, and `0 < d₀`, the central pilot is strictly positive (so no division by
zero occurs in the candidate roots), the shifted pilots at `±v, ±w` vanish, and `minGapAvg`
returns `α₁` and `α₂`. -/
theorem noiseless_recover_at_exact (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky nx ny : ℕ} (hnx : 0 < nx)
    (hny : 0 < ny) (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v w a1 a2 : ℝ} (hKv : (Kx : ℝ) * v = nx) (hKw : (Ky : ℝ) * w = ny) :
    0 < ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖ ∧
      minGapAvg
          (candPos1 a1 v ‖noiselessPilot g Pp F d0 a1 a2 (a1 + v) a2‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candNeg1 a1 v ‖noiselessPilot g Pp F d0 a1 a2 (a1 + v) a2‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candPos2 a1 v ‖noiselessPilot g Pp F d0 a1 a2 (a1 - v) a2‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candNeg2 a1 v ‖noiselessPilot g Pp F d0 a1 a2 (a1 - v) a2‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖) = a1 ∧
      minGapAvg
          (candPos1 a2 w ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 + w)‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candNeg1 a2 w ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 + w)‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candPos2 a2 w ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 - w)‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖)
          (candNeg2 a2 w ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 - w)‖
            ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖) = a2 := by
  have hy0 : 0 < ‖noiselessPilot g Pp F d0 a1 a2 a1 a2‖ := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    simp only [sub_self, mul_zero, Real.sinc_zero, abs_one, mul_one]
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
    have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
    positivity
  have hxP : ‖noiselessPilot g Pp F d0 a1 a2 (a1 + v) a2‖ = 0 := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Kx : ℝ) * Real.pi * (a1 - (a1 + v)) = -((nx : ℝ) * Real.pi) := by
      calc
        (Kx : ℝ) * Real.pi * (a1 - (a1 + v)) = -(((Kx : ℝ) * v) * Real.pi) := by ring
        _ = -((nx : ℝ) * Real.pi) := by rw [hKv]
    have hs : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - (a1 + v))) = 0 := by
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hnx.ne')
        Real.pi_ne_zero), Real.sin_nat_mul_pi, zero_div]
    rw [hs, abs_zero, mul_zero, zero_mul]
  have hxM : ‖noiselessPilot g Pp F d0 a1 a2 (a1 - v) a2‖ = 0 := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Kx : ℝ) * Real.pi * (a1 - (a1 - v)) = (nx : ℝ) * Real.pi := by
      calc
        (Kx : ℝ) * Real.pi * (a1 - (a1 - v)) = ((Kx : ℝ) * v) * Real.pi := by ring
        _ = (nx : ℝ) * Real.pi := by rw [hKv]
    have hs : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - (a1 - v))) = 0 := by
      rw [harg, Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hnx.ne')
        Real.pi_ne_zero), Real.sin_nat_mul_pi, zero_div]
    rw [hs, abs_zero, mul_zero, zero_mul]
  have hyP : ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 + w)‖ = 0 := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Ky : ℝ) * Real.pi * (a2 - (a2 + w)) = -((ny : ℝ) * Real.pi) := by
      calc
        (Ky : ℝ) * Real.pi * (a2 - (a2 + w)) = -(((Ky : ℝ) * w) * Real.pi) := by ring
        _ = -((ny : ℝ) * Real.pi) := by rw [hKw]
    have hs : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - (a2 + w))) = 0 := by
      rw [harg, Real.sinc_neg, Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hny.ne')
        Real.pi_ne_zero), Real.sin_nat_mul_pi, zero_div]
    rw [hs, abs_zero, mul_zero]
  have hyM : ‖noiselessPilot g Pp F d0 a1 a2 a1 (a2 - w)‖ = 0 := by
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Ky : ℝ) * Real.pi * (a2 - (a2 - w)) = (ny : ℝ) * Real.pi := by
      calc
        (Ky : ℝ) * Real.pi * (a2 - (a2 - w)) = ((Ky : ℝ) * w) * Real.pi := by ring
        _ = (ny : ℝ) * Real.pi := by rw [hKw]
    have hs : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - (a2 - w))) = 0 := by
      rw [harg, Real.sinc_of_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hny.ne')
        Real.pi_ne_zero), Real.sin_nat_mul_pi, zero_div]
    rw [hs, abs_zero, mul_zero]
  rw [hxP, hxM, hyP, hyM]
  exact ⟨hy0, recover_oneD_exact rfl, recover_oneD_exact rfl⟩

/-- Repaired Equations (38)–(40) of the paper (replacing `+w` by `-w` in the denominator of
Equation (39)): exact noiseless recovery of `α₂` when `β̂₁` and `β̂₂` avoid sinc nulls and
`α₂ - β̂₂ ≠ ± w / 2`. -/
theorem noiseless_recover_alpha2_repaired (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky n : ℕ} (hn : 0 < n)
    (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {w a1 a2 bh1 bh2 : ℝ} (hKw : (Ky : ℝ) * w = n)
    (hx : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0)
    (hmid1 : a2 - bh2 ≠ w / 2) (hmid2 : a2 - bh2 ≠ -(w / 2)) :
    minGapAvg
      (candPos1 bh2 w ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 + w)‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candNeg1 bh2 w ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 + w)‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candPos2 bh2 w ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 - w)‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖)
      (candNeg2 bh2 w ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 - w)‖
        ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖) = a2 := by
  have hKy_pos : (0 : ℝ) < Ky := by
    by_contra hle
    have h0 : (Ky : ℝ) = 0 := by
      have : Ky = 0 := by
        by_contra hne
        exact hle (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
      simp [this]
    rw [h0, zero_mul, zero_mul, Real.sin_zero] at hy
    exact hy rfl
  have hw_pos : 0 < w := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  have hC_pos : 0 < √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
      |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))| := by
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
    have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
    have hsx : 0 < |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))| := abs_pos.mpr hx
    positivity
  have hsin_shift : ∀ s : ℤ, Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2 + (s : ℝ) * w)) ≠ 0 := by
    intro s h0
    have harg : (Ky : ℝ) * Real.pi * (a2 - bh2 + (s : ℝ) * w) =
        (Ky : ℝ) * Real.pi * (a2 - bh2) + ((s * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
      calc
        (Ky : ℝ) * Real.pi * (a2 - bh2 + (s : ℝ) * w)
            = (Ky : ℝ) * Real.pi * (a2 - bh2) + (s : ℝ) * ((Ky : ℝ) * w) * Real.pi := by ring
        _ = (Ky : ℝ) * Real.pi * (a2 - bh2) + ((s * (n : ℤ) : ℤ) : ℝ) * Real.pi := by
            rw [hKw]
            push_cast
            ring
    rw [harg, Real.sin_add_int_mul_pi] at h0
    rcases mul_eq_zero.mp h0 with hpow0 | hsin0
    · exact absurd hpow0 (zpow_ne_zero _ (by norm_num))
    · exact hy hsin0
  have hsinc_pos : ∀ b2' : ℝ, Real.sin ((Ky : ℝ) * Real.pi * (a2 - b2')) ≠ 0 →
      0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 b2'‖ := by
    intro b2' hs'
    rw [norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have harg : (Ky : ℝ) * Real.pi * (a2 - b2') ≠ 0 := by
      intro h0
      rw [h0, Real.sin_zero] at hs'
      exact hs' rfl
    have hsinc_ne : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2')) ≠ 0 := by
      rw [Real.sinc_of_ne_zero harg]
      exact div_ne_zero hs' harg
    have hmul : √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
        |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))| *
        |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2'))| =
        (√Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) *
          |Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1))|) *
          |Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2'))| := by ring
    rw [hmul]
    exact mul_pos hC_pos (abs_pos.mpr hsinc_ne)
  have hy0 : 0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖ := hsinc_pos bh2 hy
  have hyP : 0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 + w)‖ := by
    refine hsinc_pos (bh2 + w) ?_
    rw [show a2 - (bh2 + w) = a2 - bh2 + ((-1 : ℤ) : ℝ) * w by push_cast; ring]
    exact hsin_shift (-1)
  have hyM : 0 < ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 - w)‖ := by
    refine hsinc_pos (bh2 - w) ?_
    rw [show a2 - (bh2 - w) = a2 - bh2 + ((1 : ℤ) : ℝ) * w by push_cast; ring]
    exact hsin_shift 1
  have hrP := pilotMag_ratio_shift_y g hPp hF hd0 hLx hLy hKw hx hy
  have hrM := pilotMag_ratio_shift_y_neg g hPp hF hd0 hLx hLy hKw hx hy
  exact recover_oneD_of_ratios hw_pos hy0 hyP hyM hrP hrM hmid1 hmid2

/-- Complete joint noiseless five-pilot recovery theorem for `(α₁, α₂)` using the five pilot
measurements at `(β̂₁, β̂₂)`, `(β̂₁ ± v, β̂₂)`, and `(β̂₁, β̂₂ ± w)`. -/
theorem noiseless_five_pilot_recovery (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky nx ny : ℕ} (hnx : 0 < nx)
    (hny : 0 < ny) (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v w a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = nx) (hKw : (Ky : ℝ) * w = ny)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0)
    (hmx1 : a1 - bh1 ≠ v / 2) (hmx2 : a1 - bh1 ≠ -(v / 2))
    (hmy1 : a2 - bh2 ≠ w / 2) (hmy2 : a2 - bh2 ≠ -(w / 2)) :
    let y0 := ‖noiselessPilot g Pp F d0 a1 a2 bh1 bh2‖
    let ypx := ‖noiselessPilot g Pp F d0 a1 a2 (bh1 + v) bh2‖
    let ymx := ‖noiselessPilot g Pp F d0 a1 a2 (bh1 - v) bh2‖
    let ypy := ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 + w)‖
    let ymy := ‖noiselessPilot g Pp F d0 a1 a2 bh1 (bh2 - w)‖
    minGapAvg (candPos1 bh1 v ypx y0) (candNeg1 bh1 v ypx y0)
        (candPos2 bh1 v ymx y0) (candNeg2 bh1 v ymx y0) = a1 ∧
      minGapAvg (candPos1 bh2 w ypy y0) (candNeg1 bh2 w ypy y0)
        (candPos2 bh2 w ymy y0) (candNeg2 bh2 w ymy y0) = a2 := by
  have hsx : Real.sinc ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0 := by
    have hKx_ne : (Kx : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul, Real.sin_zero] at hx
      exact hx rfl
    have hu_ne : a1 - bh1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Real.sin_zero] at hx
      exact hx rfl
    have harg : (Kx : ℝ) * Real.pi * (a1 - bh1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hKx_ne Real.pi_ne_zero) hu_ne
    rw [Real.sinc_of_ne_zero harg]
    exact div_ne_zero hx harg
  have hsy : Real.sinc ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0 := by
    have hKy_ne : (Ky : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul, Real.sin_zero] at hy
      exact hy rfl
    have hu_ne : a2 - bh2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Real.sin_zero] at hy
      exact hy rfl
    have harg : (Ky : ℝ) * Real.pi * (a2 - bh2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hKy_ne Real.pi_ne_zero) hu_ne
    rw [Real.sinc_of_ne_zero harg]
    exact div_ne_zero hy harg
  exact ⟨noiseless_recover_alpha1 g hPp hF hd0 hnx hLx hLy hKv hx hsy hmx1 hmx2,
    noiseless_recover_alpha2_repaired g hPp hF hd0 hny hLx hLy hKw hsx hy hmy1 hmy2⟩

private lemma sinc_pi_div_two : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
  rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
  ring

/-- Counterexample refuting the literal printed Equation (39) (`main.tex:588`) and Equation (40)
with the erroneous `+w` term in the denominator: under valid Fraunhofer, integer-wavelength,
in-range `[-1, 1]`, and non-null hypotheses (`K_x = K_y = 4`, `v = w = 1/4`, `α₁ = 0`,
`α₂ = 3/8`, `β̂₁ = 1/8`, `β̂₂ = 0`), literal Equations (39)–(40) yield `3/40 ≠ 3/8`. -/
theorem literal_eq39_fails_to_recover_alpha2 :
    ∃ (g : LisbtArray) (Pp d0 theta phi bh1 bh2 v w : ℝ) (F : ℝ≥0) (Kx Ky nx ny : ℕ),
      0 < Pp ∧ 0 < F ∧ 2 * g.diagSq / g.lam ≤ d0 ∧
      theta ∈ Set.Icc 0 (Real.pi / 2) ∧ phi ∈ Set.Icc 0 (2 * Real.pi) ∧
      bh1 ∈ Set.Icc (-1 : ℝ) 1 ∧ bh2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < nx ∧ 0 < ny ∧ g.lx = (Kx : ℝ) * g.lam ∧ g.ly = (Ky : ℝ) * g.lam ∧
      (Kx : ℝ) * v = nx ∧ (Ky : ℝ) * w = ny ∧
      Real.sin ((Kx : ℝ) * Real.pi * (alpha1 theta phi - bh1)) ≠ 0 ∧
      Real.sin ((Ky : ℝ) * Real.pi * (alpha2 theta phi - bh2)) ≠ 0 ∧
      alpha2 theta phi - bh2 ≠ w / 2 ∧ alpha2 theta phi - bh2 ≠ -(w / 2) ∧
      let y0 := ‖noiselessPilot g Pp F d0 (alpha1 theta phi) (alpha2 theta phi) bh1 bh2‖
      let ypy := ‖noiselessPilot g Pp F d0 (alpha1 theta phi) (alpha2 theta phi) bh1 (bh2 + w)‖
      let ymy := ‖noiselessPilot g Pp F d0 (alpha1 theta phi) (alpha2 theta phi) bh1 (bh2 - w)‖
      minGapAvg (candPos1 bh2 w ypy y0) (candNeg1 bh2 w ypy y0)
        (cand2LiteralPos bh2 w ypy ymy y0) (cand2LiteralNeg bh2 w ypy ymy y0) ≠
          alpha2 theta phi := by
  let g : LisbtArray :=
    { hx := 7
      hy := 7
      dr := 4 / 15
      lam := 1
      hdr := by norm_num
      hlam := by norm_num }
  refine ⟨g, 1, 100, Real.arcsin (3 / 8), Real.pi / 2, 1 / 8, 0, 1 / 4, 1 / 4, 1, 4, 4, 1, 1,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have hdiag : g.diagSq = 32 := by
      rw [LisbtArray.diagSq_def, LisbtArray.lx_def, LisbtArray.ly_def, LisbtArray.mx_def,
        LisbtArray.my_def]
      norm_num [g]
    rw [hdiag]
    norm_num [g]
  · exact ⟨Real.arcsin_nonneg.mpr (by norm_num), Real.arcsin_le_pi_div_two _⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · rw [LisbtArray.lx_def, LisbtArray.mx_def]; norm_num [g]
  · rw [LisbtArray.ly_def, LisbtArray.my_def]; norm_num [g]
  · norm_num
  · norm_num
  · have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    rw [ha1]
    norm_num
    rw [show (4 : ℝ) * Real.pi * (1 / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2]
    norm_num
    rw [show (4 : ℝ) * Real.pi * (3 / 8) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2]
    norm_num
  · dsimp only
    have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    have hLx : g.lx = (4 : ℕ) * g.lam := by rw [LisbtArray.lx_def, LisbtArray.mx_def]; norm_num [g]
    have hLy : g.ly = (4 : ℕ) * g.lam := by rw [LisbtArray.ly_def, LisbtArray.my_def]; norm_num [g]
    have hsx : Real.sinc ((4 : ℕ) * Real.pi * (0 - (1 / 8 : ℝ))) ≠ 0 := by
      rw [show (4 : ℕ) * Real.pi * (0 - (1 / 8 : ℝ)) = -(Real.pi / 2) by push_cast; ring,
        Real.sinc_neg, sinc_pi_div_two]
      exact div_ne_zero two_ne_zero Real.pi_ne_zero
    let C : ℝ := √1 * (√((1 : ℝ≥0) : ℝ) * g.lam / (4 * Real.pi * 100)) *
      (g.mx : ℝ) * (g.my : ℝ) * |Real.sinc ((4 : ℕ) * Real.pi * (0 - (1 / 8 : ℝ)))| /
      (Real.pi / 2)
    have hC_pos : 0 < C := by
      have hlam := g.hlam
      have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
      have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
      have hsx' : 0 < |Real.sinc ((4 : ℕ) * Real.pi * (0 - (1 / 8 : ℝ)))| := abs_pos.mpr hsx
      dsimp only [C]
      positivity
    have hy0_eq : ‖noiselessPilot g 1 1 100 (alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2))
        (alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2)) (1 / 8) 0‖ = C * (1 / 3) := by
      rw [ha1, ha2, norm_noiselessPilot_eq g 1 1 (by norm_num) hLx hLy]
      have hs : |Real.sinc ((4 : ℕ) * Real.pi * (3 / 8 - 0))| = 1 / (3 * (Real.pi / 2)) := by
        have harg : (4 : ℕ) * Real.pi * (3 / 8 - (0 : ℝ)) = 3 * (Real.pi / 2) := by
          push_cast; ring
        rw [harg, Real.sinc_of_ne_zero (by positivity), abs_div,
          show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two, abs_neg, abs_one,
          abs_of_pos (by positivity)]
      rw [hs]
      dsimp only [C]
      ring
    have hypy_eq : ‖noiselessPilot g 1 1 100 (alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2))
        (alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2)) (1 / 8) (0 + 1 / 4)‖ = C := by
      rw [ha1, ha2, norm_noiselessPilot_eq g 1 1 (by norm_num) hLx hLy]
      have hs : |Real.sinc ((4 : ℕ) * Real.pi * (3 / 8 - (0 + 1 / 4)))| = 1 / (Real.pi / 2) := by
        have harg : (4 : ℕ) * Real.pi * (3 / 8 - (0 + 1 / 4 : ℝ)) = Real.pi / 2 := by
          push_cast; ring
        rw [harg, sinc_pi_div_two, abs_of_pos (by positivity)]
        ring
      rw [hs]
      dsimp only [C]
      ring
    have hymy_eq : ‖noiselessPilot g 1 1 100 (alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2))
        (alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2)) (1 / 8) (0 - 1 / 4)‖ = C * (1 / 5) := by
      rw [ha1, ha2, norm_noiselessPilot_eq g 1 1 (by norm_num) hLx hLy]
      have hs : |Real.sinc ((4 : ℕ) * Real.pi * (3 / 8 - (0 - 1 / 4)))| =
          1 / (5 * (Real.pi / 2)) := by
        have harg : (4 : ℕ) * Real.pi * (3 / 8 - (0 - 1 / 4 : ℝ)) = 5 * (Real.pi / 2) := by
          push_cast; ring
        rw [harg, Real.sinc_of_ne_zero (by positivity), abs_div,
          show 5 * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_pi_div_two, abs_one,
          abs_of_pos (by positivity)]
      rw [hs]
      dsimp only [C]
      ring
    rw [hy0_eq, hypy_eq, hymy_eq, ha2]
    have hc1 : candPos1 (0 : ℝ) (1 / 4) C (C * (1 / 3)) = 3 / 16 := by
      rw [candPos1_def, show C / (C + C * (1 / 3)) = 3 / 4 by rw [div_eq_iff (by linarith)]; ring]
      norm_num
    have hc2 : candNeg1 (0 : ℝ) (1 / 4) C (C * (1 / 3)) = 3 / 8 := by
      rw [candNeg1_def, show C / (C - C * (1 / 3)) = 3 / 2 by rw [div_eq_iff (by linarith)]; ring]
      norm_num
    have hc3 : cand2LiteralPos (0 : ℝ) (1 / 4) C (C * (1 / 5)) (C * (1 / 3)) = -3 / 40 := by
      rw [cand2LiteralPos_def, show (C * (1 / 5)) / (-C + C * (1 / 3)) = -(3 / 10) by
        rw [div_eq_iff (by linarith)]; ring]
      norm_num
    have hc4 : cand2LiteralNeg (0 : ℝ) (1 / 4) C (C * (1 / 5)) (C * (1 / 3)) = -3 / 80 := by
      rw [cand2LiteralNeg_def, show (C * (1 / 5)) / (-C - C * (1 / 3)) = -(3 / 20) by
        rw [div_eq_iff (by linarith)]; ring]
      norm_num
    rw [hc1, hc2, hc3, hc4, minGapAvg_def]
    norm_num

/-! ### 3. Remark 2: Sinc Nulls and Half-Bin Peak Shift (`main.tex:597`) -/

/-- Exact characterization of the sinc nulls in Remark 2 (`main.tex:597`): `noiselessPilot` vanishes
if and only if `β₁ = α₁ ± q / K_x` or `β₂ = α₂ ± q / K_y` for some strictly positive integer
`q ≥ 1`. (Note Remark 2 writes `q ∈ ℕ`; `q = 0` corresponds to the main-lobe peak `sinc(0) = 1`.)
-/
theorem noiselessPilot_eq_zero_iff (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky : ℕ}
    (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam) (a1 a2 b1 b2 : ℝ) :
    noiselessPilot g Pp F d0 a1 a2 b1 b2 = 0 ↔
      (∃ q : ℕ, 0 < q ∧ (b1 = a1 + (q : ℝ) / Kx ∨ b1 = a1 - (q : ℝ) / Kx)) ∨
      (∃ q : ℕ, 0 < q ∧ (b2 = a2 + (q : ℝ) / Ky ∨ b2 = a2 - (q : ℝ) / Ky)) := by
  have hKx_pos : (0 : ℝ) < Kx := by
    have hpos := g.lx_pos
    rw [hLx] at hpos
    exact (mul_pos_iff_of_pos_right g.hlam).mp hpos
  have hKy_pos : (0 : ℝ) < Ky := by
    have hpos := g.ly_pos
    rw [hLy] at hpos
    exact (mul_pos_iff_of_pos_right g.hlam).mp hpos
  have hnorm_iff : noiselessPilot g Pp F d0 a1 a2 b1 b2 = 0 ↔
      Real.sinc ((Kx : ℝ) * Real.pi * (a1 - b1)) = 0 ∨
      Real.sinc ((Ky : ℝ) * Real.pi * (a2 - b2)) = 0 := by
    rw [← norm_eq_zero, norm_noiselessPilot_eq g Pp F hd0 hLx hLy]
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    have hmx : (0 : ℝ) < g.mx := Nat.cast_pos.mpr g.mx_pos
    have hmy : (0 : ℝ) < g.my := Nat.cast_pos.mpr g.my_pos
    have hC : 0 < √Pp * (√(F : ℝ) * g.lam / (4 * Real.pi * d0)) * (g.mx : ℝ) * (g.my : ℝ) := by
      positivity
    rw [mul_assoc (_ * _ * _ * _), mul_eq_zero, or_iff_right hC.ne', mul_eq_zero, abs_eq_zero,
      abs_eq_zero]
  have hsinc_iff : ∀ (K : ℕ) (hK : (0 : ℝ) < K) (a b : ℝ),
      Real.sinc ((K : ℝ) * Real.pi * (a - b)) = 0 ↔
        ∃ q : ℕ, 0 < q ∧ (b = a + (q : ℝ) / K ∨ b = a - (q : ℝ) / K) := by
    intro K hK a b
    constructor
    · intro hz
      have harg_ne : (K : ℝ) * Real.pi * (a - b) ≠ 0 := by
        intro h0
        rw [h0, Real.sinc_zero] at hz
        exact one_ne_zero hz
      rw [Real.sinc_of_ne_zero harg_ne, div_eq_zero_iff, or_iff_left harg_ne,
        Real.sin_eq_zero_iff] at hz
      rcases hz with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := by
        intro hk0
        rw [hk0, Int.cast_zero, zero_mul] at hk
        exact harg_ne hk.symm
      refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_ne, ?_⟩
      rcases Int.natAbs_eq k with hkpos | hkneg
      · right
        have hk' : (k : ℝ) = (k.natAbs : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) hkpos
        rw [hk'] at hk
        field_simp [hK.ne']
        have : (K : ℝ) * (a - b) = k.natAbs := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          linarith
        linarith
      · left
        have hk' : (k : ℝ) = -(k.natAbs : ℝ) := by
          simpa using congrArg (Int.cast : ℤ → ℝ) hkneg
        rw [hk'] at hk
        field_simp [hK.ne']
        have : (K : ℝ) * (a - b) = -(k.natAbs : ℝ) := by
          apply mul_right_cancel₀ Real.pi_ne_zero
          linarith
        linarith
    · rintro ⟨q, hq, hb | hb⟩
      · have harg : (K : ℝ) * Real.pi * (a - b) = -((q : ℝ) * Real.pi) := by
          rw [hb]
          field_simp [hK.ne']
          ring
        have hne : -((q : ℝ) * Real.pi) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') Real.pi_ne_zero)
        rw [harg, Real.sinc_of_ne_zero hne, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div]
      · have harg : (K : ℝ) * Real.pi * (a - b) = (q : ℝ) * Real.pi := by
          rw [hb]
          field_simp [hK.ne']
          ring
        have hne : (q : ℝ) * Real.pi ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') Real.pi_ne_zero
        rw [harg, Real.sinc_of_ne_zero hne, Real.sin_nat_mul_pi, zero_div]
  rw [hnorm_iff, hsinc_iff Kx hKx_pos a1 b1, hsinc_iff Ky hKy_pos a2 b2]

/-- Remark 2 (`main.tex:597`) half-bin shift away from nulls: shifting a null coordinate
`α + k / K` by `1 / (2 K)` places `K π (α - b)` at a half-integer multiple of `π`, yielding
`|sin(K π (α - b))| = 1`, `sinc ≠ 0`, and explicit nonzero amplitude `2 / (|2k + 1| π)`. -/
theorem abs_sin_half_bin_shift_eq_one {K : ℕ} (hK : 0 < K) (a : ℝ) (k : ℤ) :
    let b := a + (k : ℝ) / K + 1 / (2 * (K : ℝ))
    |Real.sin ((K : ℝ) * Real.pi * (a - b))| = 1 ∧
      Real.sinc ((K : ℝ) * Real.pi * (a - b)) ≠ 0 ∧
      |Real.sinc ((K : ℝ) * Real.pi * (a - b))| = 2 / (|(2 * (k : ℝ) + 1)| * Real.pi) := by
  dsimp only
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have harg : (K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ)))) =
      -(Real.pi / 2) + (-k : ℤ) * Real.pi := by
    field_simp [hK_pos.ne']
    push_cast
    ring
  have hsin : |Real.sin ((K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ)))))| = 1 := by
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, Real.sin_neg, Real.sin_pi_div_two, abs_neg,
      abs_one, mul_one, abs_zpow, abs_neg, abs_one, one_zpow]
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by
    intro h0
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have harg' : (K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ)))) =
      -(2 * (k : ℝ) + 1) * Real.pi / 2 := by
    field_simp [hK_pos.ne']
    ring
  have harg_ne : (K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ)))) ≠ 0 := by
    rw [harg']
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2k1) Real.pi_ne_zero) two_ne_zero
  have hsinc_ne :
      Real.sinc ((K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ))))) ≠ 0 := by
    rw [Real.sinc_of_ne_zero harg_ne]
    refine div_ne_zero ?_ harg_ne
    intro h0
    rw [h0, abs_zero] at hsin
    exact zero_ne_one hsin
  have hsinc_abs : |Real.sinc ((K : ℝ) * Real.pi * (a - (a + (k : ℝ) / K + 1 / (2 * (K : ℝ)))))| =
      2 / (|(2 * (k : ℝ) + 1)| * Real.pi) := by
    rw [Real.sinc_of_ne_zero harg_ne, abs_div, hsin, harg',
      show -(2 * (k : ℝ) + 1) * Real.pi / 2 = -((2 * (k : ℝ) + 1) * Real.pi / 2) by ring,
      abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two, one_div_div]
  exact ⟨hsin, hsinc_ne, hsinc_abs⟩

end Papers.arxiv_2112_02874

end
