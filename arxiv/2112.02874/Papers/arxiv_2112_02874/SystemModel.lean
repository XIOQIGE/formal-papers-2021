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

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# BS Aperture System Model, 3D Array Geometry, and Optimal Phase Shifts

Formalizes Section 2 (Equations (1)–(10)), Table I, and the achievable rate formula
(Equation (55), Section 5) of arXiv:2112.02874v2 ("Parametric Channel Estimation for LoS Dominated
Holographic Massive MIMO Systems").

## Main declarations

* `Papers.«arxiv-2112.02874».LisbtArray`: planar odd-grid BS aperture geometry with spacing
  `dr > 0` and carrier wavelength `lam > 0`, instantiated on the Table I configuration
  `table1Array`.
* `Papers.«arxiv-2112.02874».elementPos`, `Papers.«arxiv-2112.02874».userPos`,
  `Papers.«arxiv-2112.02874».elementDist`: canonical 3D Euclidean positions in
  `EuclideanSpace ℝ (Fin 3)` and exact cosine-rule / direction-cosine distance identities.
* `Papers.«arxiv-2112.02874».elementChannel`, `Papers.«arxiv-2112.02874».arrayChannel`,
  `Papers.«arxiv-2112.02874».receivedPower`, `Papers.«arxiv-2112.02874».achievableRate`:
  exact LoS channel `G(β)`, received power, and achievable rate.
* `Papers.«arxiv-2112.02874».receivedPower_le_optimal`,
  `Papers.«arxiv-2112.02874».receivedPower_le_optimal_param`,
  `Papers.«arxiv-2112.02874».achievableRate_le_optimal`: optimality of the phase shifts
  `β_{m_x, m_y} = mod(k_0 d_{m_x, m_y}, 2π)` for received power and achievable rate.

## Source correspondence

* `main.tex:247-275` (Eq. (1)–(2)): `LisbtArray`, `elementPos`, `elementChannel`, `arrayChannel`
* `main.tex:290-300` (Eq. (3)–(4)): `receivedPower`, `optimalNearPhase`, `receivedPower_le_optimal`
* `main.tex:314-349` (Eq. (5)–(10)): `elementDist_eq_cosine_rule`, `cos_angle_userPos_elementPos`,
  `elementDist_eq_alpha`, `optimalNearPhaseParam`, `receivedPower_le_optimal_param`
* `main.tex:736-751` (Table I) and `main.tex:781-784` (Eq. (55)): `table1Array`, `achievableRate`
-/

public section

namespace Papers.arxiv_2112_02874

open scoped RealInnerProductSpace NNReal

/-- Planar odd-grid LISBT surface lying in the `x`-`y` plane centered at the origin, with
`(2 * hx + 1) × (2 * hy + 1)` phase-shifting elements at uniform spacing `dr > 0` and carrier
wavelength `lam > 0`. -/
@[ext]
structure LisbtArray where
  /-- Half the number of off-center elements along the `x`-axis (`M_x = 2 * hx + 1`). -/
  hx : ℕ
  /-- Half the number of off-center elements along the `y`-axis (`M_y = 2 * hy + 1`). -/
  hy : ℕ
  /-- Spacing `d_r > 0` between neighboring phase-shifting elements. -/
  dr : ℝ
  /-- Carrier wavelength `λ > 0`. -/
  lam : ℝ
  /-- Positivity of element spacing. -/
  hdr : 0 < dr
  /-- Positivity of carrier wavelength. -/
  hlam : 0 < lam

namespace LisbtArray

/-- Number of elements `M_x = 2 * hx + 1` along the `x`-axis. -/
def mx (g : LisbtArray) : ℕ := 2 * g.hx + 1

/-- Number of elements `M_y = 2 * hy + 1` along the `y`-axis. -/
def my (g : LisbtArray) : ℕ := 2 * g.hy + 1

/-- Width `L_x = M_x * d_r` of the LISBT surface along the `x`-axis. -/
def lx (g : LisbtArray) : ℝ := (g.mx : ℝ) * g.dr

/-- Length `L_y = M_y * d_r` of the LISBT surface along the `y`-axis. -/
def ly (g : LisbtArray) : ℝ := (g.my : ℝ) * g.dr

/-- Wave number `k_0 = 2π / λ`. -/
noncomputable def k0 (g : LisbtArray) : ℝ := 2 * Real.pi / g.lam

/-- Squared diagonal `D_ITS^2 = L_x^2 + L_y^2` of the rectangular surface. -/
def diagSq (g : LisbtArray) : ℝ := g.lx ^ 2 + g.ly ^ 2

/-- Diagonal `D_ITS = √(L_x^2 + L_y^2)` of the rectangular surface. -/
noncomputable def diag (g : LisbtArray) : ℝ := √g.diagSq

/-- Symmetric integer index set `[-hx, hx]` along the `x`-axis. -/
def xIndices (g : LisbtArray) : Finset ℤ := Finset.Icc (-(g.hx : ℤ)) g.hx

/-- Symmetric integer index set `[-hy, hy]` along the `y`-axis. -/
def yIndices (g : LisbtArray) : Finset ℤ := Finset.Icc (-(g.hy : ℤ)) g.hy

theorem mx_def (g : LisbtArray) : g.mx = 2 * g.hx + 1 := by rfl
theorem my_def (g : LisbtArray) : g.my = 2 * g.hy + 1 := by rfl
theorem lx_def (g : LisbtArray) : g.lx = (g.mx : ℝ) * g.dr := by rfl
theorem ly_def (g : LisbtArray) : g.ly = (g.my : ℝ) * g.dr := by rfl
theorem k0_def (g : LisbtArray) : g.k0 = 2 * Real.pi / g.lam := by rfl
theorem diagSq_def (g : LisbtArray) : g.diagSq = g.lx ^ 2 + g.ly ^ 2 := by rfl
theorem diag_def (g : LisbtArray) : g.diag = √g.diagSq := by rfl
theorem xIndices_def (g : LisbtArray) : g.xIndices = Finset.Icc (-(g.hx : ℤ)) g.hx := by rfl
theorem yIndices_def (g : LisbtArray) : g.yIndices = Finset.Icc (-(g.hy : ℤ)) g.hy := by rfl

@[simp]
lemma mem_xIndices_iff {g : LisbtArray} {m : ℤ} :
    m ∈ g.xIndices ↔ -(g.hx : ℤ) ≤ m ∧ m ≤ g.hx := by
  simp [xIndices_def]

@[simp]
lemma mem_yIndices_iff {g : LisbtArray} {m : ℤ} :
    m ∈ g.yIndices ↔ -(g.hy : ℤ) ≤ m ∧ m ≤ g.hy := by
  simp [yIndices_def]

lemma mx_pos (g : LisbtArray) : 0 < g.mx := by rw [mx_def]; omega
lemma my_pos (g : LisbtArray) : 0 < g.my := by rw [my_def]; omega

lemma lx_pos (g : LisbtArray) : 0 < g.lx :=
  mul_pos (Nat.cast_pos.mpr g.mx_pos) g.hdr

lemma ly_pos (g : LisbtArray) : 0 < g.ly :=
  mul_pos (Nat.cast_pos.mpr g.my_pos) g.hdr

lemma k0_pos (g : LisbtArray) : 0 < g.k0 :=
  div_pos Real.two_pi_pos g.hlam

lemma diagSq_pos (g : LisbtArray) : 0 < g.diagSq :=
  add_pos (sq_pos_of_pos g.lx_pos) (sq_pos_of_pos g.ly_pos)

lemma diag_pos (g : LisbtArray) : 0 < g.diag :=
  Real.sqrt_pos.mpr g.diagSq_pos

lemma diag_sq (g : LisbtArray) : g.diag ^ 2 = g.diagSq :=
  Real.sq_sqrt g.diagSq_pos.le

lemma abs_xIndex_dr_le (g : LisbtArray) {mx : ℤ} (hmx : mx ∈ g.xIndices) :
    |(mx : ℝ) * g.dr| ≤ g.lx / 2 := by
  rw [mem_xIndices_iff] at hmx
  have h1 : |(mx : ℝ)| ≤ (g.hx : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hmx.1, by exact_mod_cast hmx.2⟩
  have h2 : (g.hx : ℝ) ≤ (g.mx : ℝ) / 2 := by
    rw [mx_def]
    push_cast
    linarith
  rw [abs_mul, abs_of_pos g.hdr]
  calc
    |(mx : ℝ)| * g.dr ≤ (g.hx : ℝ) * g.dr := mul_le_mul_of_nonneg_right h1 g.hdr.le
    _ ≤ ((g.mx : ℝ) / 2) * g.dr := mul_le_mul_of_nonneg_right h2 g.hdr.le
    _ = g.lx / 2 := by rw [lx_def]; ring

lemma abs_yIndex_dr_le (g : LisbtArray) {my : ℤ} (hmy : my ∈ g.yIndices) :
    |(my : ℝ) * g.dr| ≤ g.ly / 2 := by
  rw [mem_yIndices_iff] at hmy
  have h1 : |(my : ℝ)| ≤ (g.hy : ℝ) := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hmy.1, by exact_mod_cast hmy.2⟩
  have h2 : (g.hy : ℝ) ≤ (g.my : ℝ) / 2 := by
    rw [my_def]
    push_cast
    linarith
  rw [abs_mul, abs_of_pos g.hdr]
  calc
    |(my : ℝ)| * g.dr ≤ (g.hy : ℝ) * g.dr := mul_le_mul_of_nonneg_right h1 g.hdr.le
    _ ≤ ((g.my : ℝ) / 2) * g.dr := mul_le_mul_of_nonneg_right h2 g.hdr.le
    _ = g.ly / 2 := by rw [ly_def]; ring

end LisbtArray

/-- Non-degenerate LISBT configuration from Table I of the paper: `257 × 257` elements
(`hx = hy = 128`), carrier wavelength `λ = 0.01 m` (`30 GHz`), and spacing `d_r = λ / 4`. -/
noncomputable def table1Array : LisbtArray where
  hx := 128
  hy := 128
  dr := 0.01 / 4
  lam := 0.01
  hdr := by norm_num
  hlam := by norm_num

lemma table1Array_hx : table1Array.hx = 128 := by rfl
lemma table1Array_hy : table1Array.hy = 128 := by rfl
lemma table1Array_dr : table1Array.dr = 0.01 / 4 := by rfl
lemma table1Array_lam : table1Array.lam = 0.01 := by rfl

lemma table1Array_mx : table1Array.mx = 257 := by
  rw [LisbtArray.mx_def, table1Array_hx]

lemma table1Array_my : table1Array.my = 257 := by
  rw [LisbtArray.my_def, table1Array_hy]

/-- First directional parameter `α₁(θ, φ) = sin θ * cos φ`. -/
noncomputable def alpha1 (theta phi : ℝ) : ℝ := Real.sin theta * Real.cos phi

/-- Second directional parameter `α₂(θ, φ) = sin θ * sin φ`. -/
noncomputable def alpha2 (theta phi : ℝ) : ℝ := Real.sin theta * Real.sin phi

theorem alpha1_def (theta phi : ℝ) : alpha1 theta phi = Real.sin theta * Real.cos phi := by rfl
theorem alpha2_def (theta phi : ℝ) : alpha2 theta phi = Real.sin theta * Real.sin phi := by rfl

lemma alpha1_sq_add_alpha2_sq (theta phi : ℝ) :
    alpha1 theta phi ^ 2 + alpha2 theta phi ^ 2 = Real.sin theta ^ 2 := by
  rw [alpha1_def, alpha2_def]
  have h : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  calc
    (Real.sin theta * Real.cos phi) ^ 2 + (Real.sin theta * Real.sin phi) ^ 2
        = Real.sin theta ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) := by ring
    _ = Real.sin theta ^ 2 := by rw [h, mul_one]

lemma alpha1_sq_add_alpha2_sq_le_one (theta phi : ℝ) :
    alpha1 theta phi ^ 2 + alpha2 theta phi ^ 2 ≤ 1 := by
  rw [alpha1_sq_add_alpha2_sq]
  exact Real.sin_sq_le_one theta

lemma abs_alpha1_le_one (theta phi : ℝ) : |alpha1 theta phi| ≤ 1 := by
  have h : alpha1 theta phi ^ 2 ≤ 1 := by
    have := alpha1_sq_add_alpha2_sq_le_one theta phi
    nlinarith [sq_nonneg (alpha2 theta phi)]
  nlinarith [sq_abs (alpha1 theta phi)]

lemma abs_alpha2_le_one (theta phi : ℝ) : |alpha2 theta phi| ≤ 1 := by
  have h : alpha2 theta phi ^ 2 ≤ 1 := by
    have := alpha1_sq_add_alpha2_sq_le_one theta phi
    nlinarith [sq_nonneg (alpha1 theta phi)]
  nlinarith [sq_abs (alpha2 theta phi)]

/-- 3D Cartesian position `(m_x d_r, m_y d_r, 0)` of the `(m_x, m_y)`-th phase-shifting element
in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def elementPos (g : LisbtArray) (mx my : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(mx : ℝ) * g.dr, (my : ℝ) * g.dr, 0]

/-- 3D Cartesian position `(d₀ sin θ cos φ, d₀ sin θ sin φ, d₀ cos θ)` of the user in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def userPos (d0 theta phi : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[d0 * Real.sin theta * Real.cos phi,
     d0 * Real.sin theta * Real.sin phi,
     d0 * Real.cos theta]

/-- Euclidean distance `d_{m_x, m_y}` between the user and the `(m_x, m_y)`-th element. -/
noncomputable def elementDist (g : LisbtArray) (d0 theta phi : ℝ) (mx my : ℤ) : ℝ :=
  dist (userPos d0 theta phi) (elementPos g mx my)

theorem elementPos_def (g : LisbtArray) (mx my : ℤ) :
    elementPos g mx my = !₂[(mx : ℝ) * g.dr, (my : ℝ) * g.dr, 0] := by rfl

theorem userPos_def (d0 theta phi : ℝ) :
    userPos d0 theta phi = !₂[d0 * Real.sin theta * Real.cos phi,
      d0 * Real.sin theta * Real.sin phi, d0 * Real.cos theta] := by rfl

theorem elementDist_def (g : LisbtArray) (d0 theta phi : ℝ) (mx my : ℤ) :
    elementDist g d0 theta phi mx my = dist (userPos d0 theta phi) (elementPos g mx my) := by rfl

@[simp]
lemma elementPos_apply (g : LisbtArray) (mx my : ℤ) (i : Fin 3) :
    elementPos g mx my i = ![(mx : ℝ) * g.dr, (my : ℝ) * g.dr, 0] i := by
  rw [elementPos_def]

@[simp]
lemma userPos_apply (d0 theta phi : ℝ) (i : Fin 3) :
    userPos d0 theta phi i = ![d0 * Real.sin theta * Real.cos phi,
      d0 * Real.sin theta * Real.sin phi, d0 * Real.cos theta] i := by
  rw [userPos_def]

lemma norm_sq_userPos (d0 theta phi : ℝ) :
    ‖userPos d0 theta phi‖ ^ 2 = d0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [userPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 : Real.cos phi ^ 2 + Real.sin phi ^ 2 = 1 := Real.cos_sq_add_sin_sq phi
  have h2 : Real.sin theta ^ 2 + Real.cos theta ^ 2 = 1 := Real.sin_sq_add_cos_sq theta
  calc
    (d0 * Real.sin theta * Real.cos phi) ^ 2 + (d0 * Real.sin theta * Real.sin phi) ^ 2 +
        (d0 * Real.cos theta) ^ 2
        = d0 ^ 2 * (Real.sin theta ^ 2 * (Real.cos phi ^ 2 + Real.sin phi ^ 2) +
            Real.cos theta ^ 2) := by ring
    _ = d0 ^ 2 := by rw [h1, mul_one, h2, mul_one]

lemma norm_userPos {d0 : ℝ} (hd0 : 0 ≤ d0) (theta phi : ℝ) :
    ‖userPos d0 theta phi‖ = d0 := by
  have h := norm_sq_userPos d0 theta phi
  nlinarith [norm_nonneg (userPos d0 theta phi)]

lemma norm_sq_elementPos (g : LisbtArray) (mx my : ℤ) :
    ‖elementPos g mx my‖ ^ 2 = g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [elementPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma norm_elementPos (g : LisbtArray) (mx my : ℤ) :
    ‖elementPos g mx my‖ = g.dr * √((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) := by
  have hnonneg : 0 ≤ (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_elementPos, Real.sqrt_mul (sq_nonneg g.dr),
    Real.sqrt_sq g.hdr.le]

lemma inner_userPos_elementPos (g : LisbtArray) (d0 theta phi : ℝ) (mx my : ℤ) :
    ⟪userPos d0 theta phi, elementPos g mx my⟫ =
      d0 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [userPos_apply, elementPos_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, alpha1_def, alpha2_def, RCLike.inner_apply, conj_trivial]
  ring

/-- Equation (6) of the paper: cosine of the angle `δ_{m_x, m_y}` between the user vector and
the `(m_x, m_y)`-th element vector. -/
theorem cos_angle_userPos_elementPos (g : LisbtArray) {d0 : ℝ} (hd0 : 0 < d0) (theta phi : ℝ)
    {mx my : ℤ} (hxy : mx ≠ 0 ∨ my ≠ 0) :
    Real.cos (InnerProductGeometry.angle (userPos d0 theta phi) (elementPos g mx my)) =
      ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi) /
        √((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) := by
  have hsq : 0 < (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 := by
    rcases hxy with hx | hy
    · have : (mx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
      positivity
    · have : (my : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
      positivity
  have hsqrt : √((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
  rw [InnerProductGeometry.cos_angle, inner_userPos_elementPos, norm_userPos hd0.le,
    norm_elementPos]
  have hdr : g.dr ≠ 0 := g.hdr.ne'
  have hd0' : d0 ≠ 0 := hd0.ne'
  field_simp [hdr, hd0', hsqrt]

/-- Equation (5) of the paper: cosine-rule expression for the Euclidean distance `d_{m_x, m_y}`. -/
theorem elementDist_eq_cosine_rule (g : LisbtArray) {d0 : ℝ} (hd0 : 0 ≤ d0) (theta phi : ℝ)
    (mx my : ℤ) :
    elementDist g d0 theta phi mx my =
      √(d0 ^ 2 + g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) -
        2 * d0 * g.dr * √((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) *
          Real.cos (InnerProductGeometry.angle (userPos d0 theta phi)
            (elementPos g mx my))) := by
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (userPos d0 theta phi) (elementPos g mx my)
  rw [norm_userPos hd0, norm_elementPos] at hc
  rw [elementDist_def, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    norm_sq_userPos, norm_sq_elementPos, ← hc]
  ring_nf

/-- Equation (7) of the paper: closed-form distance `d_{m_x, m_y}` in terms of
`d₀`, `α₁ = sin θ cos φ`, and `α₂ = sin θ sin φ`. -/
theorem elementDist_eq_alpha (g : LisbtArray) (d0 theta phi : ℝ) (mx my : ℤ) :
    elementDist g d0 theta phi mx my =
      √(d0 ^ 2 + g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) -
        2 * d0 * g.dr * ((mx : ℝ) * alpha1 theta phi + (my : ℝ) * alpha2 theta phi)) := by
  rw [elementDist_def, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    norm_sq_userPos, norm_sq_elementPos, inner_userPos_elementPos]
  ring_nf

lemma elementDist_pos_of_lt {g : LisbtArray} {d0 : ℝ} (hd0 : g.diag / 2 < d0)
    (theta phi : ℝ) {mx my : ℤ} (hmx : mx ∈ g.xIndices) (hmy : my ∈ g.yIndices) :
    0 < elementDist g d0 theta phi mx my := by
  have hd0_pos : 0 < d0 := lt_trans (div_pos g.diag_pos two_pos) hd0
  rw [elementDist_def, dist_pos]
  intro heq
  have hnorm : ‖userPos d0 theta phi‖ = ‖elementPos g mx my‖ := congrArg norm heq
  rw [norm_userPos hd0_pos.le, norm_elementPos] at hnorm
  have hsq : d0 ^ 2 = g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) := by
    have h1 := congrArg (fun t : ℝ ↦ t ^ 2) hnorm
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hx := g.abs_xIndex_dr_le hmx
  have hy := g.abs_yIndex_dr_le hmy
  have hle : g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) ≤ (g.diag / 2) ^ 2 := by
    have hxsq : ((mx : ℝ) * g.dr) ^ 2 ≤ (g.lx / 2) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (half_pos g.lx_pos)]
      exact hx
    have hysq : ((my : ℝ) * g.dr) ^ 2 ≤ (g.ly / 2) ^ 2 := by
      rw [sq_le_sq, abs_of_pos (half_pos g.ly_pos)]
      exact hy
    calc
      g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2)
          = ((mx : ℝ) * g.dr) ^ 2 + ((my : ℝ) * g.dr) ^ 2 := by ring
      _ ≤ (g.lx / 2) ^ 2 + (g.ly / 2) ^ 2 := add_le_add hxsq hysq
      _ = g.diagSq / 4 := by rw [LisbtArray.diagSq_def]; ring
      _ = (g.diag / 2) ^ 2 := by rw [← g.diag_sq]; ring
  have hgt : (g.diag / 2) ^ 2 < d0 ^ 2 := by
    nlinarith [div_pos g.diag_pos two_pos]
  linarith

/-- Principal residue `mod(x, 2π) ∈ [0, 2π)`. -/
noncomputable def modTwoPi (x : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 x

theorem modTwoPi_def (x : ℝ) : modTwoPi x = toIcoMod Real.two_pi_pos 0 x := by rfl

lemma modTwoPi_mem (x : ℝ) : modTwoPi x ∈ Set.Ico 0 (2 * Real.pi) :=
  toIcoMod_mem_Ico' Real.two_pi_pos x

lemma cexp_modTwoPi_mul_I (x : ℝ) :
    Complex.exp ((modTwoPi x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I) := by
  have hk : modTwoPi x + (toIcoDiv Real.two_pi_pos 0 x : ℤ) • (2 * Real.pi) = x :=
    toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
  have hdiff : x = modTwoPi x + (toIcoDiv Real.two_pi_pos 0 x : ℤ) * (2 * Real.pi) := by
    simpa [zsmul_eq_mul] using hk.symm
  conv_rhs => rw [hdiff]
  push_cast
  rw [add_mul, Complex.exp_add]
  have hper : Complex.exp
      (((toIcoDiv Real.two_pi_pos 0 x : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
    rw [mul_right_comm, mul_assoc]
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      Complex.exp_int_mul_two_pi_mul_I (toIcoDiv Real.two_pi_pos 0 x)
  rw [hper, mul_one]

lemma cexp_neg_modTwoPi_mul_I (x : ℝ) :
    Complex.exp (-((modTwoPi x : ℂ) * Complex.I)) =
      Complex.exp (-((x : ℂ) * Complex.I)) := by
  rw [Complex.exp_neg, Complex.exp_neg, cexp_modTwoPi_mul_I]

/-- Equation (1) of the paper: LoS channel coefficient `t_{m_x, m_y}` between the
`(m_x, m_y)`-th phase-shifting element and the user, with nonnegative radiation power
pattern `F : ℝ≥0`. -/
noncomputable def elementChannel (g : LisbtArray) (F : ℝ≥0) (d : ℝ) : ℂ :=
  ((g.lam * √(F : ℝ) / (4 * Real.pi * d) : ℝ) : ℂ) *
    Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I)

/-- Equation (2) of the paper: total LISBT-user channel `H(β)` for phase shifts `β`. -/
noncomputable def arrayChannel (g : LisbtArray) (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ) : ℂ :=
  ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
    Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
      elementChannel g (F mx my) (d mx my)

/-- Equation (3) of the paper: received power `P_r(β) = P_t |H(β)|^2` at the user. -/
noncomputable def receivedPower (g : LisbtArray) (Pt : ℝ) (F : ℤ → ℤ → ℝ≥0)
    (d β : ℤ → ℤ → ℝ) : ℝ :=
  Pt * ‖arrayChannel g F d β‖ ^ 2

/-- Equation (55) of the paper: achievable rate `R = log₂(1 + P_r / N₀)`. -/
noncomputable def achievableRate (Pr N0 : ℝ) : ℝ := Real.logb 2 (1 + Pr / N0)

/-- Equation (4) of the paper: optimal near-field phase shift `mod(k₀ d_{m_x, m_y}, 2π)`. -/
noncomputable def optimalNearPhase (g : LisbtArray) (d : ℤ → ℤ → ℝ) (mx my : ℤ) : ℝ :=
  modTwoPi (g.k0 * d mx my)

/-- Equation (10) of the paper: parametric optimal phase shift in terms of
`(d₀, α₁, α₂)`. -/
noncomputable def optimalNearPhaseParam (g : LisbtArray) (d0 a1 a2 : ℝ) (mx my : ℤ) : ℝ :=
  modTwoPi (g.k0 * √(d0 ^ 2 + g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) -
    2 * d0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2)))

theorem elementChannel_def (g : LisbtArray) (F : ℝ≥0) (d : ℝ) :
    elementChannel g F d = ((g.lam * √(F : ℝ) / (4 * Real.pi * d) : ℝ) : ℂ) *
      Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I) := by rfl

theorem arrayChannel_def (g : LisbtArray) (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ) :
    arrayChannel g F d β = ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
      Complex.exp (((β mx my : ℝ) : ℂ) * Complex.I) *
        elementChannel g (F mx my) (d mx my) := by rfl

theorem receivedPower_def (g : LisbtArray) (Pt : ℝ) (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ) :
    receivedPower g Pt F d β = Pt * ‖arrayChannel g F d β‖ ^ 2 := by rfl

theorem achievableRate_def (Pr N0 : ℝ) :
    achievableRate Pr N0 = Real.logb 2 (1 + Pr / N0) := by rfl

theorem optimalNearPhase_def (g : LisbtArray) (d : ℤ → ℤ → ℝ) (mx my : ℤ) :
    optimalNearPhase g d mx my = modTwoPi (g.k0 * d mx my) := by rfl

theorem optimalNearPhaseParam_def (g : LisbtArray) (d0 a1 a2 : ℝ) (mx my : ℤ) :
    optimalNearPhaseParam g d0 a1 a2 mx my = modTwoPi (g.k0 * √(d0 ^ 2 +
      g.dr ^ 2 * ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2) -
      2 * d0 * g.dr * ((mx : ℝ) * a1 + (my : ℝ) * a2))) := by rfl

lemma norm_elementChannel {g : LisbtArray} (F : ℝ≥0) {d : ℝ} (hd : 0 < d) :
    ‖elementChannel g F d‖ = g.lam * √(F : ℝ) / (4 * Real.pi * d) := by
  rw [elementChannel_def, Complex.norm_mul]
  have harg : -((g.k0 * d : ℝ) : ℂ) * Complex.I = ((-(g.k0 * d) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg]
  exact div_nonneg (mul_nonneg g.hlam.le (Real.sqrt_nonneg _))
    (mul_nonneg (by positivity) hd.le)

lemma normSq_elementChannel {g : LisbtArray} (F : ℝ≥0) {d : ℝ} (hd : 0 < d) :
    ‖elementChannel g F d‖ ^ 2 = (g.lam ^ 2 * (F : ℝ)) / (4 * Real.pi * d) ^ 2 := by
  rw [norm_elementChannel F hd, div_pow, mul_pow, Real.sq_sqrt F.coe_nonneg]

lemma norm_arrayChannel_le (g : LisbtArray) (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ)
    (hd : ∀ mx my, mx ∈ g.xIndices → my ∈ g.yIndices → 0 < d mx my) :
    ‖arrayChannel g F d β‖ ≤
      ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
        g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) := by
  rw [arrayChannel_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mx hmx ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun my hmy ↦ ?_)
  rw [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_elementChannel (F mx my) (hd mx my hmx hmy)]

lemma arrayChannel_optimalNearPhase (g : LisbtArray) (F : ℤ → ℤ → ℝ≥0) (d : ℤ → ℤ → ℝ) :
    arrayChannel g F d (optimalNearPhase g d) =
      ((∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
        g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) : ℝ) : ℂ) := by
  rw [arrayChannel_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun mx _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun my _ ↦ ?_
  rw [optimalNearPhase_def, cexp_modTwoPi_mul_I, elementChannel_def]
  have hcancel : Complex.exp (((g.k0 * d mx my : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((g.k0 * d mx my : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  calc
    Complex.exp (((g.k0 * d mx my : ℝ) : ℂ) * Complex.I) *
        (((g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) : ℝ) : ℂ) *
          Complex.exp (-((g.k0 * d mx my : ℝ) : ℂ) * Complex.I))
        = ((g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) : ℝ) : ℂ) *
            (Complex.exp (((g.k0 * d mx my : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((g.k0 * d mx my : ℝ) : ℂ) * Complex.I)) := by ring
    _ = ((g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) : ℝ) : ℂ) := by rw [hcancel, mul_one]

/-- Exact maximum received power achieved at the optimal phase shift `optimalNearPhase`. -/
theorem receivedPower_optimal_eq (g : LisbtArray) (Pt : ℝ) (F : ℤ → ℤ → ℝ≥0) (d : ℤ → ℤ → ℝ)
    (hd : ∀ mx my, mx ∈ g.xIndices → my ∈ g.yIndices → 0 < d mx my) :
    receivedPower g Pt F d (optimalNearPhase g d) =
      Pt * (∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
        g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my)) ^ 2 := by
  rw [receivedPower_def, arrayChannel_optimalNearPhase]
  have hnonneg : 0 ≤ ∑ mx ∈ g.xIndices, ∑ my ∈ g.yIndices,
      g.lam * √((F mx my : ℝ)) / (4 * Real.pi * d mx my) := by
    refine Finset.sum_nonneg fun mx hmx ↦ Finset.sum_nonneg fun my hmy ↦ ?_
    exact div_nonneg (mul_nonneg g.hlam.le (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (hd mx my hmx hmy).le)
  rw [Complex.norm_of_nonneg hnonneg]

/-- Equation (4) optimality theorem: `optimalNearPhase` maximizes received power `P_r(β)`
over all phase configurations `β`. -/
theorem receivedPower_le_optimal (g : LisbtArray) {Pt : ℝ} (hPt : 0 ≤ Pt)
    (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ)
    (hd : ∀ mx my, mx ∈ g.xIndices → my ∈ g.yIndices → 0 < d mx my) :
    receivedPower g Pt F d β ≤ receivedPower g Pt F d (optimalNearPhase g d) := by
  rw [receivedPower_def, receivedPower_optimal_eq g Pt F d hd]
  refine mul_le_mul_of_nonneg_left ?_ hPt
  have hle := norm_arrayChannel_le g F d β hd
  exact sq_le_sq' (by linarith [norm_nonneg (arrayChannel g F d β)]) hle

/-- Equation (10) optimality theorem: with Euclidean distances `elementDist g d0 theta phi`,
the 3-parameter configuration `optimalNearPhaseParam g d0 (alpha1 theta phi) (alpha2 theta phi)`
maximizes received power `P_r(β)`. -/
theorem receivedPower_le_optimal_param (g : LisbtArray) {Pt : ℝ} (hPt : 0 ≤ Pt)
    (d0 theta phi : ℝ) (F : ℤ → ℤ → ℝ≥0) (β : ℤ → ℤ → ℝ)
    (hd : ∀ mx my, mx ∈ g.xIndices → my ∈ g.yIndices →
      0 < elementDist g d0 theta phi mx my) :
    receivedPower g Pt F (elementDist g d0 theta phi) β ≤
      receivedPower g Pt F (elementDist g d0 theta phi)
        (optimalNearPhaseParam g d0 (alpha1 theta phi) (alpha2 theta phi)) := by
  have hEq : optimalNearPhase g (elementDist g d0 theta phi) =
      optimalNearPhaseParam g d0 (alpha1 theta phi) (alpha2 theta phi) := by
    funext mx my
    rw [optimalNearPhase_def, optimalNearPhaseParam_def, elementDist_eq_alpha]
  rw [← hEq]
  exact receivedPower_le_optimal g hPt F (elementDist g d0 theta phi) β hd

lemma achievableRate_mono {N0 Pr₁ Pr₂ : ℝ} (hN0 : 0 < N0) (h1 : 0 ≤ Pr₁) (h12 : Pr₁ ≤ Pr₂) :
    achievableRate Pr₁ N0 ≤ achievableRate Pr₂ N0 := by
  rw [achievableRate_def, achievableRate_def]
  have hpos₁ : 0 < 1 + Pr₁ / N0 := by positivity
  have hle : 1 + Pr₁ / N0 ≤ 1 + Pr₂ / N0 := by
    linarith [div_le_div_of_nonneg_right h12 hN0.le]
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq]
  · exact (Real.logb_lt_logb (by norm_num) hpos₁ hlt).le

/-- Achievable rate `R = log₂(1 + P_r / N₀)` (Equation (55)) is maximized by
`optimalNearPhase`. -/
theorem achievableRate_le_optimal (g : LisbtArray) {Pt N0 : ℝ} (hPt : 0 ≤ Pt) (hN0 : 0 < N0)
    (F : ℤ → ℤ → ℝ≥0) (d β : ℤ → ℤ → ℝ)
    (hd : ∀ mx my, mx ∈ g.xIndices → my ∈ g.yIndices → 0 < d mx my) :
    achievableRate (receivedPower g Pt F d β) N0 ≤
      achievableRate (receivedPower g Pt F d (optimalNearPhase g d)) N0 :=
  achievableRate_mono hN0 (by rw [receivedPower_def]; positivity)
    (receivedPower_le_optimal g hPt F d β hd)

end Papers.arxiv_2112_02874

end
