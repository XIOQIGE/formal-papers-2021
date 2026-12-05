module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel McGinnis and Shira Zerbib, "Line transversals in families of connected sets in the plane",
arXiv:2103.05565 (2021-03-09), https://arxiv.org/abs/2103.05565. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Circle Chord Arrangements and Open Half-Disk Regions

This module develops the planar circle-chord arrangement, open half-disk geometry, periodic
cumulative simplex parameterization, and obstruction lemmas used in the proof of the colorful
Eckhoff–Holmsen line-transversal theorem in `main.tex`.

## Main declarations

- `Papers.arxiv_2103_05565.openUnitDisk`, `Papers.arxiv_2103_05565.circlePt`,
  `Papers.arxiv_2103_05565.det2`, `Papers.arxiv_2103_05565.abs_det2_le`,
  `Papers.arxiv_2103_05565.det2_cramer`: planar unit disk, unit circle parameterization,
  2D determinant, Cauchy–Schwarz bound, and Cramer identity.
- `Papers.arxiv_2103_05565.det2_circlePt_sub`,
  `Papers.arxiv_2103_05565.det2_circlePt_sub_pos`,
  `Papers.arxiv_2103_05565.det2_circlePt_sub_eq_inner`,
  `Papers.arxiv_2103_05565.det2_chords_pos`: trigonometric determinant identities and
  crossing-chord positivity.
- `Papers.arxiv_2103_05565.halfDisk`, `Papers.arxiv_2103_05565.convex_halfDisk`,
  `Papers.arxiv_2103_05565.isOpen_halfDisk`,
  `Papers.arxiv_2103_05565.halfDisk_subset_openUnitDisk`,
  `Papers.arxiv_2103_05565.mem_halfDisk_or_opp`,
  `Papers.arxiv_2103_05565.disjoint_halfDisk_opp`,
  `Papers.arxiv_2103_05565.halfDisk_disjoint_sub`,
  `Papers.arxiv_2103_05565.isOpen_halfDisk_cover`: convexity, openness, chord dichotomy,
  disjointness, and compact-cover open stability.
- `Papers.arxiv_2103_05565.cumSum`, `Papers.arxiv_2103_05565.chordSegment`,
  `Papers.arxiv_2103_05565.circleRegion`,
  `Papers.arxiv_2103_05565.circleRegion_eq_empty_of_zero`,
  `Papers.arxiv_2103_05565.isOpen_circleRegion_cover`,
  `Papers.arxiv_2103_05565.mem_circleRegion_of_isConnected_disjoint_chords`: cumulative
  periodic sums, chord segments, open circle regions, and the connected-set covering lemma.
- `Papers.arxiv_2103_05565.not_both_tight_of_circleRegion_six`,
  `Papers.arxiv_2103_05565.not_line_transversal_of_circleRegion_four`: tight-triple obstruction
  for 6 regions and line-transversal obstruction for 4 regions.

## Source correspondence

- Specification file: `main.tex`
- Section 2 (`` proof setup and Figure 1): `openUnitDisk`, `circlePt`, `det2`,
  `halfDisk`, `cumSum`, `chordSegment`, `circleRegion`, `circleRegion_eq_empty_of_zero`,
  `isOpen_circleRegion_cover`, `mem_circleRegion_of_isConnected_disjoint_chords`, and
  `not_both_tight_of_circleRegion_six`.
- Section 3 (Concluding remarks, 4-family colorful $T(4)$ variant):
  `not_line_transversal_of_circleRegion_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_05565

section DiskCircleDet

/-- The open unit disk in the Euclidean plane $\mathbb{R}^2$. -/
noncomputable def openUnitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Definitional unfolding of `openUnitDisk`. -/
lemma openUnitDisk_def : openUnitDisk = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [openUnitDisk]

/-- A point in $\mathbb{R}^2$ lies in `openUnitDisk` if and only if its norm is $< 1$. -/
@[simp, grind =]
lemma mem_openUnitDisk_iff {z : EuclideanSpace ℝ (Fin 2)} : z ∈ openUnitDisk ↔ ‖z‖ < 1 := by
  simp [openUnitDisk, Metric.mem_ball, dist_zero_right]

/-- The open unit disk `openUnitDisk` is convex. -/
lemma convex_openUnitDisk : Convex ℝ openUnitDisk := convex_ball 0 1

/-- The open unit disk `openUnitDisk` is open. -/
lemma isOpen_openUnitDisk : IsOpen openUnitDisk := Metric.isOpen_ball

/-- Unit-circle parameterization $t \mapsto (\cos(2\pi t), \sin(2\pi t))$ in $\mathbb{R}^2$. -/
noncomputable def circlePt (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `circlePt`. -/
lemma circlePt_def (t : ℝ) :
    circlePt t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  rw [circlePt]

@[simp, grind =]
lemma circlePt_zero_coord (t : ℝ) : circlePt t 0 = Real.cos (2 * Real.pi * t) := by
  rw [circlePt]; rfl

@[simp, grind =]
lemma circlePt_one_coord (t : ℝ) : circlePt t 1 = Real.sin (2 * Real.pi * t) := by
  rw [circlePt]; rfl

/-- Every point `circlePt t` has Euclidean norm $1$. -/
@[simp]
lemma norm_circlePt (t : ℝ) : ‖circlePt t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [circlePt_zero_coord, circlePt_one_coord, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The parameterization `circlePt` is $1$-periodic. -/
@[simp]
lemma circlePt_add_one (t : ℝ) : circlePt (t + 1) = circlePt t := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, circlePt_zero_coord]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · simp only [Fin.mk_one, circlePt_one_coord]
    rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Integer-shift periodicity of `circlePt`. -/
lemma circlePt_add_nat (t : ℝ) (k : ℕ) : circlePt (t + k) = circlePt t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, circlePt_add_one, ih]

/-- The unit-circle parameterization `circlePt` is continuous. -/
lemma continuous_circlePt : Continuous circlePt := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * t); fun_prop
  · change Continuous fun t : ℝ ↦ Real.sin (2 * Real.pi * t); fun_prop

/-- Planar $2 \times 2$ determinant $\det_2(u, v) = u_0 v_1 - u_1 v_0$ on $\mathbb{R}^2$. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `det2`. -/
lemma det2_def (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := by
  rw [det2]

@[simp] lemma det2_zero_left (v : EuclideanSpace ℝ (Fin 2)) : det2 0 v = 0 := by simp [det2]
@[simp] lemma det2_zero_right (u : EuclideanSpace ℝ (Fin 2)) : det2 u 0 = 0 := by simp [det2]
@[simp] lemma det2_self (u : EuclideanSpace ℝ (Fin 2)) : det2 u u = 0 := by
  simp [det2, mul_comm]

lemma det2_swap (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = -det2 v u := by simp [det2]; ring
lemma det2_neg_left (u v : EuclideanSpace ℝ (Fin 2)) : det2 (-u) v = -det2 u v := by
  simp [det2]; ring
lemma det2_neg_right (u v : EuclideanSpace ℝ (Fin 2)) : det2 u (-v) = -det2 u v := by
  simp [det2]; ring
lemma det2_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by simp [det2]; ring
lemma det2_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by simp [det2]; ring
lemma det2_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 2)) :
    det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by simp [det2]; ring
lemma det2_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by simp [det2]; ring
lemma det2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (c • u) v = c * det2 u v := by simp [det2]; ring
lemma det2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u (c • v) = c * det2 u v := by simp [det2]; ring

/-- The $2 \times 2$ determinant `det2` is continuous on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
lemma continuous_det2 :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ det2 p.1 p.2) := by
  unfold det2; fun_prop

private lemma norm_sq_fin2 (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (by positivity)

/-- Hadamard / Cauchy–Schwarz inequality for `det2`: $|\det_2(u, v)| \le \|u\| \|v\|$. -/
theorem abs_det2_le (u v : EuclideanSpace ℝ (Fin 2)) : |det2 u v| ≤ ‖u‖ * ‖v‖ := by
  have hid : (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) - (u 0 * v 1 - u 1 * v 0) ^ 2 =
      (u 0 * v 0 + u 1 * v 1) ^ 2 := by ring
  have hsq : det2 u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_fin2 u, norm_sq_fin2 v, det2]
    linarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  exact Real.sqrt_le_sqrt hsq

/-- Planar Cramer / Grassmann–Plücker identity for three vectors in $\mathbb{R}^2$. -/
theorem det2_cramer (d₁ d₂ d₃ : EuclideanSpace ℝ (Fin 2)) :
    det2 d₂ d₃ • d₁ + det2 d₃ d₁ • d₂ + det2 d₁ d₂ • d₃ = 0 := by
  ext i; fin_cases i <;> simp [det2] <;> ring

end DiskCircleDet

section CircleTrigIdentities

private lemma sin_pi_mul_pos {d : ℝ} (h₀ : 0 < d) (h₁ : d < 1) : 0 < Real.sin (Real.pi * d) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h₀) (mul_lt_of_lt_one_right Real.pi_pos h₁)

/-- Half-angle sine factorization of the signed area determined by three points on the circle. -/
theorem det2_circlePt_sub (t₁ t₂ t : ℝ) :
    det2 (circlePt t₁ - circlePt t₂) (circlePt t - circlePt t₂) =
      4 * Real.sin (Real.pi * (t₂ - t₁)) * Real.sin (Real.pi * (t - t₁)) *
        Real.sin (Real.pi * (t₂ - t)) := by
  have hdet : det2 (circlePt t₁ - circlePt t₂) (circlePt t - circlePt t₂) =
      Real.sin (2 * Real.pi * (t - t₁)) + Real.sin (2 * Real.pi * (t₂ - t)) -
        Real.sin (2 * Real.pi * (t₂ - t₁)) := by
    simp only [det2, PiLp.sub_apply, circlePt_zero_coord, circlePt_one_coord]
    rw [show 2 * Real.pi * (t - t₁) = 2 * Real.pi * t - 2 * Real.pi * t₁ by ring,
      show 2 * Real.pi * (t₂ - t) = 2 * Real.pi * t₂ - 2 * Real.pi * t by ring,
      show 2 * Real.pi * (t₂ - t₁) = 2 * Real.pi * t₂ - 2 * Real.pi * t₁ by ring,
      Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  rw [hdet]
  set x := Real.pi * (t - t₁)
  set y := Real.pi * (t₂ - t)
  rw [show Real.pi * (t₂ - t₁) = x + y by dsimp [x, y]; ring,
    show 2 * Real.pi * (t - t₁) = 2 * x by dsimp [x]; ring,
    show 2 * Real.pi * (t₂ - t) = 2 * y by dsimp [y]; ring,
    show 2 * Real.pi * (t₂ - t₁) = 2 * (x + y) by dsimp [x, y]; ring,
    Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination -2 * Real.sin x * Real.cos x * Real.sin_sq_add_cos_sq y -
    2 * Real.sin y * Real.cos y * Real.sin_sq_add_cos_sq x

/-- Positivity of `det2 (circlePt t₁ - circlePt t₂) (circlePt t - circlePt t₂)` on the open
counterclockwise arc $t_1 < t < t_2 < t_1 + 1$. -/
theorem det2_circlePt_sub_pos {t₁ t t₂ : ℝ} (h₁ : t₁ < t) (h₂ : t < t₂) (h₃ : t₂ < t₁ + 1) :
    0 < det2 (circlePt t₁ - circlePt t₂) (circlePt t - circlePt t₂) := by
  rw [det2_circlePt_sub]
  have hs1 := sin_pi_mul_pos (d := t₂ - t₁) (by linarith) (by linarith)
  have hs2 := sin_pi_mul_pos (d := t - t₁) (by linarith) (by linarith)
  have hs3 := sin_pi_mul_pos (d := t₂ - t) (by linarith) (by linarith)
  positivity

/-- Inner-product normal form of the chord linear functional on $\mathbb{R}^2$. -/
theorem det2_circlePt_sub_eq_inner (t₁ t₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂) =
      2 * Real.sin (Real.pi * (t₂ - t₁)) *
        (inner ℝ (circlePt ((t₁ + t₂) / 2)) z - Real.cos (Real.pi * (t₂ - t₁))) := by
  set m := Real.pi * (t₁ + t₂)
  set d := Real.pi * (t₂ - t₁)
  rw [det2, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, circlePt_zero_coord, circlePt_one_coord,
    RCLike.inner_apply, conj_trivial]
  rw [show 2 * Real.pi * t₁ = m - d by dsimp [m, d]; ring,
    show 2 * Real.pi * t₂ = m + d by dsimp [m, d]; ring,
    show 2 * Real.pi * ((t₁ + t₂) / 2) = m by dsimp [m]; ring,
    Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  linear_combination -2 * Real.sin d * Real.cos d * Real.sin_sq_add_cos_sq m

/-- Crossing-chord determinant positivity: if $a < b < c < d < a + 1$, then the oriented chord
vectors `circlePt a - circlePt c` and `circlePt b - circlePt d` have strictly positive
determinant. -/
theorem det2_chords_pos {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 1) :
    0 < det2 (circlePt a - circlePt c) (circlePt b - circlePt d) := by
  rw [show circlePt b - circlePt d = (circlePt b - circlePt c) - (circlePt d - circlePt c) by abel,
    det2_sub_right]
  have hpos1 := det2_circlePt_sub_pos hab hbc (by linarith)
  have hneg2 : det2 (circlePt a - circlePt c) (circlePt d - circlePt c) < 0 := by
    rw [det2_circlePt_sub]
    have hs1 := sin_pi_mul_pos (d := c - a) (by linarith) (by linarith)
    have hs2 := sin_pi_mul_pos (d := d - a) (by linarith) (by linarith)
    have hs3 : Real.sin (Real.pi * (c - d)) < 0 := by
      rw [show Real.pi * (c - d) = -(Real.pi * (d - c)) by ring, Real.sin_neg]
      exact neg_lt_zero.mpr (sin_pi_mul_pos (d := d - c) (by linarith) (by linarith))
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by positivity) hs1) hs2) hs3
  linarith

end CircleTrigIdentities

section HalfDisk

/-- Open half-disk of `openUnitDisk` cut out by the oriented chord from `circlePt t₂` to
`circlePt t₁`, equal to `∅` when `t₂ ≤ t₁` and `openUnitDisk` when `t₁ + 1 ≤ t₂`. -/
noncomputable def halfDisk (t₁ t₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if t₂ ≤ t₁ then ∅
  else if t₁ + 1 ≤ t₂ then openUnitDisk
  else {z ∈ openUnitDisk | 0 < det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂)}

/-- Definitional unfolding of `halfDisk`. -/
lemma halfDisk_def (t₁ t₂ : ℝ) :
    halfDisk t₁ t₂ =
      if t₂ ≤ t₁ then ∅
      else if t₁ + 1 ≤ t₂ then openUnitDisk
      else {z ∈ openUnitDisk | 0 < det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂)} := by
  rw [halfDisk]

/-- `halfDisk t₁ t₂` is empty whenever `t₂ ≤ t₁`. -/
lemma halfDisk_eq_empty {t₁ t₂ : ℝ} (h : t₂ ≤ t₁) : halfDisk t₁ t₂ = ∅ := by simp [halfDisk, h]

/-- `halfDisk t₁ t₂` equals `openUnitDisk` whenever `t₁ < t₂` and `t₁ + 1 ≤ t₂`. -/
lemma halfDisk_eq_openUnitDisk {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₁ + 1 ≤ t₂) :
    halfDisk t₁ t₂ = openUnitDisk := by simp [halfDisk, not_le.mpr h₁, h₂]

/-- Membership in `halfDisk t₁ t₂` in the nondegenerate strict regime `t₁ < t₂ < t₁ + 1`. -/
lemma mem_halfDisk_iff_of_lt {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ < t₁ + 1)
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ halfDisk t₁ t₂ ↔
      z ∈ openUnitDisk ∧ 0 < det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂) := by
  simp [halfDisk, not_le.mpr h₁, not_le.mpr h₂]

/-- Translation of both endpoints by $1$ leaves `halfDisk` invariant. -/
@[simp]
lemma halfDisk_add_one (t₁ t₂ : ℝ) : halfDisk (t₁ + 1) (t₂ + 1) = halfDisk t₁ t₂ := by
  simp [halfDisk, circlePt_add_one]

/-- Translation of both endpoints by a natural number $k$ leaves `halfDisk` invariant. -/
lemma halfDisk_add_nat (t₁ t₂ : ℝ) (k : ℕ) : halfDisk (t₁ + k) (t₂ + k) = halfDisk t₁ t₂ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, ← add_assoc, ← add_assoc, halfDisk_add_one, ih]

private lemma det2_opp_eq_neg {t₁ t₂ : ℝ} (z : EuclideanSpace ℝ (Fin 2)) :
    det2 (circlePt t₂ - circlePt t₁) (z - circlePt t₁) =
      -det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂) := by
  rw [show circlePt t₂ - circlePt t₁ = -(circlePt t₁ - circlePt t₂) by abel,
    show z - circlePt t₁ = (z - circlePt t₂) - (circlePt t₁ - circlePt t₂) by abel,
    det2_neg_left, det2_sub_right, det2_self, sub_zero]

private lemma det2_opp_lt_zero {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ < t₁ + 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ halfDisk t₂ (t₁ + 1)) :
    det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂) < 0 := by
  have hz' := (mem_halfDisk_iff_of_lt h₂ (by linarith)).mp hz
  rw [circlePt_add_one] at hz'
  linarith [hz'.2, det2_opp_eq_neg (t₁ := t₁) (t₂ := t₂) z]

/-- Every half-disk `halfDisk t₁ t₂` is convex. -/
theorem convex_halfDisk (t₁ t₂ : ℝ) : Convex ℝ (halfDisk t₁ t₂) := by
  rw [halfDisk_def]
  split_ifs
  · exact convex_empty
  · exact convex_openUnitDisk
  · change Convex ℝ (openUnitDisk ∩ {z | 0 < det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂)})
    refine convex_openUnitDisk.inter fun x hx y hy a b ha hb hab ↦ ?_
    have hvec : (a • x + b • y) - circlePt t₂ =
        a • (x - circlePt t₂) + b • (y - circlePt t₂) := by
      conv_lhs => rw [← one_smul ℝ (circlePt t₂), ← hab, add_smul]
      rw [smul_sub, smul_sub]; abel
    change 0 < det2 (circlePt t₁ - circlePt t₂) ((a • x + b • y) - circlePt t₂)
    rw [hvec, det2_add_right, det2_smul_right, det2_smul_right]
    change 0 < det2 (circlePt t₁ - circlePt t₂) (x - circlePt t₂) at hx
    change 0 < det2 (circlePt t₁ - circlePt t₂) (y - circlePt t₂) at hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hy
    · linarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]

/-- Every half-disk `halfDisk t₁ t₂` is open in $\mathbb{R}^2$. -/
theorem isOpen_halfDisk (t₁ t₂ : ℝ) : IsOpen (halfDisk t₁ t₂) := by
  rw [halfDisk_def]; split_ifs
  · exact isOpen_empty
  · exact isOpen_openUnitDisk
  · change IsOpen (openUnitDisk ∩
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦
        det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂)) ⁻¹' Set.Ioi 0))
    exact isOpen_openUnitDisk.inter (isOpen_Ioi.preimage
      (continuous_det2.comp (continuous_const.prodMk (continuous_id.sub continuous_const))))

/-- Every half-disk `halfDisk t₁ t₂` is contained in `openUnitDisk`. -/
theorem halfDisk_subset_openUnitDisk (t₁ t₂ : ℝ) : halfDisk t₁ t₂ ⊆ openUnitDisk := by
  rw [halfDisk_def]; split_ifs
  · exact Set.empty_subset _
  · exact Set.Subset.rfl
  · exact fun _ hz ↦ hz.1

/-- Disjointness of two non-overlapping half-disks: if $t_1 \le t_2 \le t_3 \le t_4 \le t_1 + 1$,
then `halfDisk t₁ t₂` and `halfDisk t₃ t₄` are disjoint. -/
theorem halfDisk_disjoint_sub {t₁ t₂ t₃ t₄ : ℝ} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    (h₃₄ : t₃ ≤ t₄) (h₄₁ : t₄ ≤ t₁ + 1) : Disjoint (halfDisk t₁ t₂) (halfDisk t₃ t₄) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases eq_or_lt_of_le h₁₂ with rfl | ht₁₂
  · rw [halfDisk_eq_empty le_rfl] at hz₁; exact hz₁
  rcases eq_or_lt_of_le h₃₄ with rfl | ht₃₄
  · rw [halfDisk_eq_empty le_rfl] at hz₂; exact hz₂
  rw [mem_halfDisk_iff_of_lt ht₁₂ (by linarith)] at hz₁
  rw [mem_halfDisk_iff_of_lt ht₃₄ (by linarith)] at hz₂
  set δ₁ := Real.pi * (t₂ - t₁)
  set δ₂ := Real.pi * (t₄ - t₃)
  set m₁ := (t₁ + t₂) / 2
  set m₂ := (t₃ + t₄) / 2
  have hs₁ := sin_pi_mul_pos (sub_pos.mpr ht₁₂) (by linarith)
  have hs₂ := sin_pi_mul_pos (sub_pos.mpr ht₃₄) (by linarith)
  have hinner₁ : Real.cos δ₁ < inner ℝ (circlePt m₁) z := by
    have hmul : 0 < Real.sin δ₁ * (inner ℝ (circlePt m₁) z - Real.cos δ₁) := by
      linarith [det2_circlePt_sub_eq_inner t₁ t₂ z ▸ hz₁.2]
    exact sub_pos.mp ((pos_iff_pos_of_mul_pos hmul).mp hs₁)
  have hinner₂ : Real.cos δ₂ < inner ℝ (circlePt m₂) z := by
    have hmul : 0 < Real.sin δ₂ * (inner ℝ (circlePt m₂) z - Real.cos δ₂) := by
      linarith [det2_circlePt_sub_eq_inner t₃ t₄ z ▸ hz₂.2]
    exact sub_pos.mp ((pos_iff_pos_of_mul_pos hmul).mp hs₂)
  let w : EuclideanSpace ℝ (Fin 2) := Real.sin δ₂ • circlePt m₁ + Real.sin δ₁ • circlePt m₂
  have hwz_gt : Real.sin (δ₁ + δ₂) < inner ℝ w z := by
    have hlin : inner ℝ w z =
        Real.sin δ₂ * inner ℝ (circlePt m₁) z + Real.sin δ₁ * inner ℝ (circlePt m₂) z := by
      simp [w, inner_add_left, inner_smul_left]
    have h1 := mul_lt_mul_of_pos_left hinner₁ hs₂
    have h2 := mul_lt_mul_of_pos_left hinner₂ hs₁
    rw [Real.sin_add, hlin]; linarith
  have hδ_le_pi : δ₁ + δ₂ ≤ Real.pi := by
    dsimp [δ₁, δ₂]; rw [← mul_add]; exact mul_le_of_le_one_right Real.pi_pos.le (by linarith)
  have hcos_le : inner ℝ (circlePt m₁) (circlePt m₂) ≤ Real.cos (δ₁ + δ₂) := by
    have hic : inner ℝ (circlePt m₁) (circlePt m₂) = Real.cos (2 * Real.pi * (m₂ - m₁)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [circlePt_zero_coord, circlePt_one_coord, RCLike.inner_apply, conj_trivial]
      rw [show 2 * Real.pi * (m₂ - m₁) = 2 * Real.pi * m₂ - 2 * Real.pi * m₁ by ring,
        Real.cos_sub]
    rw [hic]
    set Δ := 2 * Real.pi * (m₂ - m₁)
    have hδ_nonneg : 0 ≤ δ₁ + δ₂ := by positivity
    have hδ_le_Δ : δ₁ + δ₂ ≤ Δ := by
      have : Δ - (δ₁ + δ₂) = 2 * Real.pi * (t₃ - t₂) := by dsimp [δ₁, δ₂, Δ, m₁, m₂]; ring
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (sub_nonneg.mpr h₂₃)]
    have hΔ_le : Δ ≤ 2 * Real.pi - (δ₁ + δ₂) := by
      have : 2 * Real.pi - (δ₁ + δ₂) - Δ = 2 * Real.pi * (t₁ + 1 - t₄) := by
        dsimp [δ₁, δ₂, Δ, m₁, m₂]; ring
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) (sub_nonneg.mpr h₄₁)]
    rcases le_total Δ Real.pi with hΔpi | _
    · exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_nonneg, hδ_le_pi⟩ ⟨by linarith, hΔpi⟩ hδ_le_Δ
    · rw [← Real.cos_two_pi_sub Δ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hδ_nonneg, hδ_le_pi⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  have hw_norm_sq : ‖w‖ ^ 2 ≤ Real.sin (δ₁ + δ₂) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hexp : inner ℝ w w =
        Real.sin δ₂ ^ 2 * ‖circlePt m₁‖ ^ 2 + Real.sin δ₁ ^ 2 * ‖circlePt m₂‖ ^ 2 +
          2 * Real.sin δ₁ * Real.sin δ₂ * inner ℝ (circlePt m₁) (circlePt m₂) := by
      simp only [w, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (circlePt m₂) (circlePt m₁),
        starRingEnd_apply, star_trivial]
      ring
    rw [hexp, norm_circlePt, norm_circlePt, one_pow, mul_one, mul_one]
    have hsin_sq : Real.sin δ₂ ^ 2 + Real.sin δ₁ ^ 2 +
        2 * Real.sin δ₁ * Real.sin δ₂ * Real.cos (δ₁ + δ₂) = Real.sin (δ₁ + δ₂) ^ 2 := by
      rw [Real.sin_add, Real.cos_add]
      linear_combination -Real.sin δ₂ ^ 2 * Real.sin_sq_add_cos_sq δ₁ -
        Real.sin δ₁ ^ 2 * Real.sin_sq_add_cos_sq δ₂
    linarith [mul_le_mul_of_nonneg_left hcos_le (mul_pos (mul_pos two_pos hs₁) hs₂).le]
  have hsin_nonneg : 0 ≤ Real.sin (δ₁ + δ₂) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hδ_le_pi
  have hw_norm : ‖w‖ ≤ Real.sin (δ₁ + δ₂) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq hsin_nonneg]
    exact Real.sqrt_le_sqrt hw_norm_sq
  have hwz_le : inner ℝ w z ≤ Real.sin (δ₁ + δ₂) := by
    have hz_norm : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz₁.1
    exact (real_inner_le_norm w z).trans
      ((mul_le_of_le_one_right (norm_nonneg w) hz_norm.le).trans hw_norm)
  linarith

/-- Complementary half-disks `halfDisk t₁ t₂` and `halfDisk t₂ (t₁ + 1)` are always disjoint. -/
theorem disjoint_halfDisk_opp (t₁ t₂ : ℝ) : Disjoint (halfDisk t₁ t₂) (halfDisk t₂ (t₁ + 1)) := by
  rcases le_or_gt t₂ t₁ with h₁ | h₁
  · rw [halfDisk_eq_empty h₁]; exact disjoint_bot_left
  · rcases le_or_gt t₂ (t₁ + 1) with h₂ | h₂
    · exact halfDisk_disjoint_sub h₁.le le_rfl h₂ le_rfl
    · rw [halfDisk_eq_empty h₂.le]; exact disjoint_bot_right

/-- Every point of `openUnitDisk` outside the chord `segment ℝ (circlePt t₁) (circlePt t₂)` lies
in one of the two complementary half-disks `halfDisk t₁ t₂` or `halfDisk t₂ (t₁ + 1)`. -/
theorem mem_halfDisk_or_opp {t₁ t₂ : ℝ} (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₁ + 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ openUnitDisk)
    (hz_seg : z ∉ segment ℝ (circlePt t₁) (circlePt t₂)) :
    z ∈ halfDisk t₁ t₂ ∨ z ∈ halfDisk t₂ (t₁ + 1) := by
  rcases eq_or_lt_of_le h₁ with rfl | ht₁₂
  · right; rwa [halfDisk_eq_openUnitDisk (lt_add_one t₁) le_rfl]
  · rcases eq_or_lt_of_le h₂ with rfl | ht₂₁
    · left; rwa [halfDisk_eq_openUnitDisk ht₁₂ le_rfl]
    · set d := det2 (circlePt t₁ - circlePt t₂) (z - circlePt t₂)
      rcases lt_trichotomy d 0 with hd_neg | hd_zero | hd_pos
      · right; rw [mem_halfDisk_iff_of_lt ht₂₁ (by linarith), circlePt_add_one]
        exact ⟨hz, by rw [det2_opp_eq_neg]; linarith⟩
      · exfalso
        apply hz_seg
        set v := circlePt t₁ - circlePt t₂
        set w := z - circlePt t₂
        have hv_ne : v ≠ 0 := by
          intro hv0
          have hmid := det2_circlePt_sub_pos (t₁ := t₁) (t := (t₁ + t₂) / 2) (t₂ := t₂)
            (by linarith) (by linarith) ht₂₁
          change 0 < det2 v (circlePt ((t₁ + t₂) / 2) - circlePt t₂) at hmid
          rw [hv0, det2_zero_left] at hmid
          exact lt_irrefl 0 hmid
        have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
        let s : ℝ := (v 0 * w 0 + v 1 * w 1) / ‖v‖ ^ 2
        have hw_eq : w = s • v := by
          have hd' : v 0 * w 1 - v 1 * w 0 = 0 := hd_zero
          ext i; fin_cases i
          · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, s]
            field_simp [hv_sq_pos.ne']; rw [norm_sq_fin2 v]; linear_combination -v 1 * hd'
          · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, s]
            field_simp [hv_sq_pos.ne']; rw [norm_sq_fin2 v]; linear_combination v 0 * hd'
        have hz_eq : z = s • circlePt t₁ + (1 - s) • circlePt t₂ := by
          calc z = circlePt t₂ + w := by dsimp [w]; abel
            _ = circlePt t₂ + s • (circlePt t₁ - circlePt t₂) := by rw [hw_eq]
            _ = s • circlePt t₁ + (1 - s) • circlePt t₂ := by
                rw [smul_sub, sub_smul, one_smul]; abel
        have hz_norm_sq : ‖z‖ ^ 2 = 1 - s * (1 - s) * ‖v‖ ^ 2 := by
          rw [hz_eq, ← real_inner_self_eq_norm_sq]
          have h12 : inner ℝ (circlePt t₁) (circlePt t₂) = 1 - ‖v‖ ^ 2 / 2 := by
            have hv_eq : ‖v‖ ^ 2 = ‖circlePt t₁‖ ^ 2 + ‖circlePt t₂‖ ^ 2 -
                2 * inner ℝ (circlePt t₁) (circlePt t₂) := by
              rw [← real_inner_self_eq_norm_sq v]
              simp only [v, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
                real_inner_comm (circlePt t₂) (circlePt t₁)]
              ring
            rw [norm_circlePt, norm_circlePt] at hv_eq; linarith
          have hexp : inner ℝ (s • circlePt t₁ + (1 - s) • circlePt t₂)
              (s • circlePt t₁ + (1 - s) • circlePt t₂) =
              s ^ 2 * ‖circlePt t₁‖ ^ 2 + (1 - s) ^ 2 * ‖circlePt t₂‖ ^ 2 +
                2 * s * (1 - s) * inner ℝ (circlePt t₁) (circlePt t₂) := by
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              real_inner_self_eq_norm_sq, real_inner_comm (circlePt t₂) (circlePt t₁),
              starRingEnd_apply, star_trivial]
            ring
          rw [hexp, norm_circlePt, norm_circlePt, h12]; ring
        have hzd : ‖z‖ ^ 2 < 1 := by
          have hz' : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
          nlinarith only [hz', norm_nonneg z]
        have hs_prod : 0 < s * (1 - s) := by nlinarith only [hz_norm_sq, hzd, hv_sq_pos]
        refine ⟨s, 1 - s, ?_, ?_, by ring, hz_eq.symm⟩ <;> nlinarith only [hs_prod]
      · left; rw [mem_halfDisk_iff_of_lt ht₁₂ ht₂₁]; exact ⟨hz, hd_pos⟩

/-- Open stability of compact coverage by a continuously varying half-disk `halfDisk (s₁ x) (s₂ x)`
over the standard simplex `kkmSimplex (Fin n)`. -/
theorem isOpen_halfDisk_cover {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ openUnitDisk) {s₁ s₂ : (Fin n → ℝ) → ℝ}
    (hs₁ : ContinuousOn s₁ (kkmSimplex (Fin n)))
    (hs₂ : ContinuousOn s₂ (kkmSimplex (Fin n)))
    (hle : ∀ x ∈ kkmSimplex (Fin n), s₁ x ≤ s₂ x ∧ s₂ x ≤ s₁ x + 1) :
    IsOpen {x : kkmSimplex (Fin n) | K ⊆ halfDisk (s₁ x.1) (s₂ x.1)} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Filter.Eventually.of_forall fun _ _ hz ↦ False.elim hz
  have hs₁_cont : Continuous (fun x : kkmSimplex (Fin n) ↦ s₁ x.1) := hs₁.domRestrict
  have hs₂_cont : Continuous (fun x : kkmSimplex (Fin n) ↦ s₂ x.1) := hs₂.domRestrict
  have hlt₀ : s₁ x₀.1 < s₂ x₀.1 := by
    by_contra hle₀; rcases hKne with ⟨z, hzK⟩
    have hz_mem := hx₀ hzK; rw [halfDisk_eq_empty (not_lt.mp hle₀)] at hz_mem; exact hz_mem
  rcases eq_or_lt_of_le (hle x₀.1 x₀.2).2 with h_eq | h_lt
  · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr_lt : r < 1 := mem_openUnitDisk_iff.mp (hK_sub hz₀K)
    let U : Set (kkmSimplex (Fin n)) :=
      {x | s₁ x.1 < s₂ x.1} ∩ {x | r < Real.cos (Real.pi * (s₁ x.1 + 1 - s₂ x.1))}
    have hU_open : IsOpen U :=
      (isOpen_lt hs₁_cont hs₂_cont).inter
        (isOpen_lt continuous_const
          (Real.continuous_cos.comp
            (continuous_const.mul ((hs₁_cont.add continuous_const).sub hs₂_cont))))
    have hx₀U : x₀ ∈ U := by
      refine ⟨hlt₀, ?_⟩
      simp only [Set.mem_ofPred_eq, h_eq]
      rw [show s₁ x₀.1 + 1 - (s₁ x₀.1 + 1) = 0 by ring, mul_zero, Real.cos_zero]
      exact hr_lt
    filter_upwards [hU_open.mem_nhds hx₀U] with x hxU z hzK
    rcases eq_or_lt_of_le (hle x.1 x.2).2 with hx_eq | hx_lt
    · rw [halfDisk_eq_openUnitDisk hxU.1 hx_eq.ge]; exact hK_sub hzK
    · rw [mem_halfDisk_iff_of_lt hxU.1 hx_lt]
      refine ⟨hK_sub hzK, ?_⟩
      set δ := s₁ x.1 + 1 - s₂ x.1
      have h1 : s₁ x.1 < s₂ x.1 := hxU.1
      have hδ0 : 0 < δ := sub_pos.mpr hx_lt
      have hδ1 : δ < 1 := by dsimp [δ]; linarith
      have hsin_pos : 0 < Real.sin (Real.pi * (s₂ x.1 - s₁ x.1)) := by
        rw [show Real.pi * (s₂ x.1 - s₁ x.1) = Real.pi - Real.pi * δ by dsimp [δ]; ring,
          Real.sin_pi_sub]
        exact sin_pi_mul_pos hδ0 hδ1
      have hcos_eq : Real.cos (Real.pi * (s₂ x.1 - s₁ x.1)) = -Real.cos (Real.pi * δ) := by
        rw [show Real.pi * (s₂ x.1 - s₁ x.1) = Real.pi - Real.pi * δ by dsimp [δ]; ring,
          Real.cos_pi_sub]
      have hcs : |inner ℝ (circlePt ((s₁ x.1 + s₂ x.1) / 2)) z| ≤ r := by
        calc |inner ℝ (circlePt ((s₁ x.1 + s₂ x.1) / 2)) z|
            ≤ ‖circlePt ((s₁ x.1 + s₂ x.1) / 2)‖ * ‖z‖ := abs_real_inner_le_norm _ _
          _ = ‖z‖ := by rw [norm_circlePt, one_mul]
          _ ≤ r := hz₀_max hzK
      have hrcos : r < Real.cos (Real.pi * δ) := hxU.2
      have hinner_gt : Real.cos (Real.pi * (s₂ x.1 - s₁ x.1)) <
          inner ℝ (circlePt ((s₁ x.1 + s₂ x.1) / 2)) z := by
        linarith [(abs_le.mp hcs).1]
      rw [det2_circlePt_sub_eq_inner]
      exact mul_pos (mul_pos two_pos hsin_pos) (sub_pos.mpr hinner_gt)
  · let g : kkmSimplex (Fin n) × EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
      det2 (circlePt (s₁ p.1.1) - circlePt (s₂ p.1.1)) (p.2 - circlePt (s₂ p.1.1))
    have hg_cont : Continuous g :=
      continuous_det2.comp
        (((continuous_circlePt.comp (hs₁_cont.comp continuous_fst)).sub
          (continuous_circlePt.comp (hs₂_cont.comp continuous_fst))).prodMk
          (continuous_snd.sub (continuous_circlePt.comp (hs₂_cont.comp continuous_fst))))
    let W : Set (kkmSimplex (Fin n) × EuclideanSpace ℝ (Fin 2)) :=
      {p | s₁ p.1.1 < s₂ p.1.1 ∧ s₂ p.1.1 < s₁ p.1.1 + 1 ∧ 0 < g p}
    have hW_open : IsOpen W :=
      (isOpen_lt (hs₁_cont.comp continuous_fst) (hs₂_cont.comp continuous_fst)).inter
        ((isOpen_lt (hs₂_cont.comp continuous_fst)
          ((hs₁_cont.comp continuous_fst).add continuous_const)).inter
          (isOpen_lt continuous_const hg_cont))
    have hsub : ({x₀} : Set (kkmSimplex (Fin n))) ×ˢ K ⊆ W := by
      rintro ⟨x, z⟩ ⟨hx_eq, hzK⟩
      rw [Set.mem_singleton_iff] at hx_eq; subst hx_eq
      exact ⟨hlt₀, h_lt, ((mem_halfDisk_iff_of_lt hlt₀ h_lt).mp (hx₀ hzK)).2⟩
    obtain ⟨U, V, hU_open, -, hx₀U, hKV, hUVW⟩ :=
      generalized_tube_lemma isCompact_singleton hK_comp hW_open hsub
    filter_upwards [hU_open.mem_nhds (hx₀U rfl)] with x hxU z hzK
    obtain ⟨hx1, hx2, hx3⟩ := hUVW (Set.mk_mem_prod hxU (hKV hzK))
    exact (mem_halfDisk_iff_of_lt hx1 hx2).mpr ⟨hK_sub hzK, hx3⟩

end HalfDisk

section CircleRegions

/-- Periodic cumulative sum of coordinates of $x : \mathrm{Fin}\,n \to \mathbb{R}$ up to index
$k : \mathbb{N}$, wrapping modulo $n$ by adding full coordinate sums. -/
def cumSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ((k / n : ℕ) : ℝ) * (∑ i, x i) +
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k % n), x i

/-- Definitional unfolding of `cumSum`. -/
lemma cumSum_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    cumSum x k = ((k / n : ℕ) : ℝ) * (∑ i, x i) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k % n), x i := by
  rw [cumSum]

@[simp]
lemma cumSum_zero {n : ℕ} (x : Fin n → ℝ) : cumSum x 0 = 0 := by simp [cumSum]

/-- Successor recurrence for `cumSum` when $0 < n$. -/
lemma cumSum_succ {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (k : ℕ) :
    cumSum x (k + 1) = cumSum x k + x ⟨k % n, Nat.mod_lt k hn⟩ := by
  have hk : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  have hr : k % n < n := Nat.mod_lt k hn
  have hnotmem : ⟨k % n, hr⟩ ∉ (Finset.univ.filter fun i : Fin n ↦ i.1 < k % n) := by simp
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hr) with hr1 | hr1
  · have hk1 : k + 1 = n * (k / n) + (k % n + 1) := by omega
    have hdiv : (k + 1) / n = k / n := by
      rw [hk1, Nat.mul_add_div hn, Nat.div_eq_of_lt hr1, add_zero]
    have hmod : (k + 1) % n = k % n + 1 := by rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k % n + 1) =
        insert ⟨k % n, hr⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k % n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    simp only [cumSum, hdiv, hmod, hfilt, Finset.sum_insert hnotmem]; ring
  · have hmul : k + 1 = n * (k / n + 1) := by rw [mul_add, mul_one]; omega
    have hdiv : (k + 1) / n = k / n + 1 := by rw [hmul, Nat.mul_div_right _ hn]
    have hmod : (k + 1) % n = 0 := by rw [hmul, Nat.mul_mod_right]
    have hfilt0 : (Finset.univ.filter fun i : Fin n ↦ i.1 < 0) = ∅ := by ext i; simp
    have hfilt_univ : insert ⟨k % n, hr⟩ (Finset.univ.filter fun i : Fin n ↦ i.1 < k % n) =
        Finset.univ := by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, iff_true]; omega
    have hsum_univ : ∑ i : Fin n, x i =
        x ⟨k % n, hr⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k % n), x i := by
      rw [← Finset.sum_insert hnotmem, hfilt_univ]
    simp only [cumSum, hdiv, hmod, hfilt0, Finset.sum_empty, add_zero, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, hsum_univ]; ring

/-- Full-period shift property of `cumSum`. -/
lemma cumSum_add_self {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    cumSum x (k + n) = cumSum x k + ∑ i, x i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cumSum]
  · simp only [cumSum, Nat.add_div_right _ hn, Nat.add_mod_right, Nat.cast_add, Nat.cast_one]
    ring

/-- Full-period shift property of `cumSum` for points on `kkmSimplex (Fin n)`. -/
lemma cumSum_add_self_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ kkmSimplex (Fin n)) (k : ℕ) :
    cumSum x (k + n) = cumSum x k + 1 := by
  rw [cumSum_add_self, (mem_kkmSimplex_iff.mp hx).2]

/-- Multiple-period shift property of `cumSum` for points on `kkmSimplex (Fin n)`. -/
lemma cumSum_add_mul_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ kkmSimplex (Fin n)) (k q : ℕ) :
    cumSum x (k + q * n) = cumSum x k + q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← add_assoc, cumSum_add_self_of_mem hx, ih, Nat.cast_succ]; ring

/-- Monotonicity of `cumSum` when all coordinates of $x$ are nonnegative. -/
lemma cumSum_mono {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    cumSum x k₁ ≤ cumSum x k₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cumSum]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, cumSum_succ hn]
      exact (ih (Nat.le_add_right k₁ d)).trans (le_add_of_nonneg_right (hx _))

/-- Strict monotonicity of `cumSum` when all coordinates of $x$ are strictly positive. -/
lemma cumSum_strictMono {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {k₁ k₂ : ℕ} (hk : k₁ < k₂) : cumSum x k₁ < cumSum x k₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hk
  rw [hd, cumSum_succ hn]
  have hle : cumSum x k₁ ≤ cumSum x (k₁ + d) :=
    cumSum_mono (fun i ↦ (hx i).le) (Nat.le_add_right k₁ d)
  linarith [hx ⟨(k₁ + d) % n, Nat.mod_lt _ hn⟩]

/-- Continuity of `cumSum · k` as a function of $x : \mathrm{Fin}\,n \to \mathbb{R}$. -/
lemma continuous_cumSum (n k : ℕ) : Continuous (fun x : Fin n → ℝ ↦ cumSum x k) := by
  unfold cumSum
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).add
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i)

/-- The $i$-th chord segment connecting antipodally indexed vertices `circlePt (cumSum x i.1)`
and `circlePt (cumSum x (i.1 + m))`. -/
noncomputable def chordSegment {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (circlePt (cumSum x i.1)) (circlePt (cumSum x (i.1 + m)))

/-- Definitional unfolding of `chordSegment`. -/
lemma chordSegment_def {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    chordSegment x i = segment ℝ (circlePt (cumSum x i.1)) (circlePt (cumSum x (i.1 + m))) := by
  rw [chordSegment]

/-- The open region `circleRegion x i` bounded by two adjacent chords and the unit circle arc
between `cumSum x i.1` and `cumSum x (i.1 + 1)`. -/
noncomputable def circleRegion {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  halfDisk (cumSum x i.1) (cumSum x (i.1 + m)) ∩
    halfDisk (cumSum x (i.1 + m + 1)) (cumSum x (i.1 + 2 * m + 1))

/-- Definitional unfolding of `circleRegion`. -/
lemma circleRegion_def {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    circleRegion x i =
      halfDisk (cumSum x i.1) (cumSum x (i.1 + m)) ∩
        halfDisk (cumSum x (i.1 + m + 1)) (cumSum x (i.1 + 2 * m + 1)) := by
  rw [circleRegion]

/-- Every `circleRegion x i` is open in $\mathbb{R}^2$. -/
lemma isOpen_circleRegion {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    IsOpen (circleRegion x i) := (isOpen_halfDisk _ _).inter (isOpen_halfDisk _ _)

/-- Every `circleRegion x i` is convex. -/
lemma convex_circleRegion {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    Convex ℝ (circleRegion x i) := (convex_halfDisk _ _).inter (convex_halfDisk _ _)

/-- Every `circleRegion x i` is contained in `openUnitDisk`. -/
lemma circleRegion_subset_openUnitDisk {m : ℕ} (x : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    circleRegion x i ⊆ openUnitDisk :=
  fun _ hz ↦ halfDisk_subset_openUnitDisk _ _ hz.1

/-- If the $i$-th simplex coordinate $x_i$ vanishes, then `circleRegion x i` is empty. -/
theorem circleRegion_eq_empty_of_zero {m : ℕ} {x : Fin (2 * m) → ℝ}
    (hx : x ∈ kkmSimplex (Fin (2 * m))) {i : Fin (2 * m)} (hxi : x i = 0) :
    circleRegion x i = ∅ := by
  have hm : 0 < 2 * m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hnn : ∀ j, 0 ≤ x j := (mem_kkmSimplex_iff.mp hx).1
  have h₁₂ : cumSum x i.1 ≤ cumSum x (i.1 + m) := cumSum_mono hnn (Nat.le_add_right _ _)
  have h₂₃ : cumSum x (i.1 + m) ≤ cumSum x (i.1 + m + 1) := cumSum_mono hnn (Nat.le_succ _)
  have h₃₄ : cumSum x (i.1 + m + 1) ≤ cumSum x (i.1 + 2 * m + 1) := cumSum_mono hnn (by omega)
  have h₄₁ : cumSum x (i.1 + 2 * m + 1) ≤ cumSum x i.1 + 1 := by
    rw [show i.1 + 2 * m + 1 = (i.1 + 1) + 2 * m by omega, cumSum_add_self_of_mem hx,
      cumSum_succ hm, show (⟨i.1 % (2 * m), Nat.mod_lt i.1 hm⟩ : Fin (2 * m)) = i from
        Fin.ext (Nat.mod_eq_of_lt i.2), hxi, add_zero]
  rw [circleRegion_def]
  exact (halfDisk_disjoint_sub h₁₂ h₂₃ h₃₄ h₄₁).inter_eq

/-- Open stability of compact coverage by `circleRegion x i` over `kkmSimplex (Fin (2 * m))`. -/
theorem isOpen_circleRegion_cover {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ openUnitDisk) (i : Fin (2 * m)) :
    IsOpen {x : kkmSimplex (Fin (2 * m)) | K ⊆ circleRegion x.1 i} := by
  have heq : {x : kkmSimplex (Fin (2 * m)) | K ⊆ circleRegion x.1 i} =
      {x : kkmSimplex (Fin (2 * m)) |
        K ⊆ halfDisk (cumSum x.1 i.1) (cumSum x.1 (i.1 + m))} ∩
      {x : kkmSimplex (Fin (2 * m)) |
        K ⊆ halfDisk (cumSum x.1 (i.1 + m + 1)) (cumSum x.1 (i.1 + 2 * m + 1))} := by
    ext x; simp [circleRegion_def, Set.subset_inter_iff]
  rw [heq]
  refine (isOpen_halfDisk_cover hK_comp hK_sub (continuous_cumSum _ _).continuousOn
    (continuous_cumSum _ _).continuousOn fun x hx ↦ ?_).inter
    (isOpen_halfDisk_cover hK_comp hK_sub (continuous_cumSum _ _).continuousOn
      (continuous_cumSum _ _).continuousOn fun x hx ↦ ?_)
  · have hnn := (mem_kkmSimplex_iff.mp hx).1
    refine ⟨cumSum_mono hnn (Nat.le_add_right _ _), ?_⟩
    rw [← cumSum_add_self_of_mem hx]; exact cumSum_mono hnn (by omega)
  · have hnn := (mem_kkmSimplex_iff.mp hx).1
    refine ⟨cumSum_mono hnn (by omega), ?_⟩
    rw [← cumSum_add_self_of_mem hx]; exact cumSum_mono hnn (by omega)

/-- If a connected set $F \subseteq \mathrm{openUnitDisk}$ is disjoint from every chord
`chordSegment x k`, then $F$ is contained in `circleRegion x i` for some active index $i$ with
$0 < x_i$. -/
theorem mem_circleRegion_of_isConnected_disjoint_chords {m : ℕ} (hm : 1 ≤ m)
    {x : Fin (2 * m) → ℝ} (hx : x ∈ kkmSimplex (Fin (2 * m)))
    {F : Set (EuclideanSpace ℝ (Fin 2))} (hF_conn : IsConnected F)
    (hF_sub : F ⊆ openUnitDisk) (hF_disj : ∀ k : Fin (2 * m), Disjoint F (chordSegment x k)) :
    ∃ i : Fin (2 * m), 0 < x i ∧ F ⊆ circleRegion x i := by
  classical
  have hm2 : 0 < 2 * m := by omega
  have hnn : ∀ j, 0 ≤ x j := (mem_kkmSimplex_iff.mp hx).1
  let H : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦
    halfDisk (cumSum x j) (cumSum x (j + m))
  have hH_per : ∀ j, H (j + 2 * m) = H j := fun j ↦ by
    dsimp [H]
    rw [show j + 2 * m + m = j + m + 2 * m by omega,
      cumSum_add_self_of_mem hx, cumSum_add_self_of_mem hx, halfDisk_add_one]
  have hH_opp : ∀ j, halfDisk (cumSum x (j + m)) (cumSum x j + 1) = H (j + m) := fun j ↦ by
    dsimp [H]; rw [← cumSum_add_self_of_mem hx, show j + m + m = j + 2 * m by omega]
  have hH_dich : ∀ j, (F ⊆ H j ∨ F ⊆ H (j + m)) ∧ Disjoint (H j) (H (j + m)) := fun j ↦ by
    have hdisj_H : Disjoint (H j) (H (j + m)) := by
      rw [← hH_opp j]; exact disjoint_halfDisk_opp _ _
    have hj1 : cumSum x j ≤ cumSum x (j + m) := cumSum_mono hnn (Nat.le_add_right _ _)
    have hj2 : cumSum x (j + m) ≤ cumSum x j + 1 := by
      rw [← cumSum_add_self_of_mem hx]; exact cumSum_mono hnn (by omega)
    have hF_seg : Disjoint F (segment ℝ (circlePt (cumSum x j)) (circlePt (cumSum x (j + m)))) := by
      let j' : Fin (2 * m) := ⟨j % (2 * m), Nat.mod_lt j hm2⟩
      have heq_seg : segment ℝ (circlePt (cumSum x j)) (circlePt (cumSum x (j + m))) =
          chordSegment x j' := by
        have hq : j = j'.1 + (j / (2 * m)) * (2 * m) := by
          dsimp [j']; rw [Nat.mul_comm (j / (2 * m)) (2 * m), add_comm]
          exact (Nat.div_add_mod j (2 * m)).symm
        have hq2 : j + m = (j'.1 + m) + (j / (2 * m)) * (2 * m) := by omega
        rw [chordSegment_def, hq2, hq, cumSum_add_mul_of_mem hx, cumSum_add_mul_of_mem hx,
          circlePt_add_nat, circlePt_add_nat]
      rw [heq_seg]; exact hF_disj j'
    have hF_uni : F ⊆ H j ∪ H (j + m) := fun z hzF ↦ by
      rw [← hH_opp j]
      exact mem_halfDisk_or_opp hj1 hj2 (hF_sub hzF) (Set.disjoint_left.mp hF_seg hzF)
    exact ⟨hF_conn.isPreconnected.subset_or_subset (isOpen_halfDisk _ _)
      (isOpen_halfDisk _ _) hdisj_H hF_uni, hdisj_H⟩
  have hnot_both : ∀ j, F ⊆ H j → ¬ (F ⊆ H (j + m)) := fun j hHj hHjm ↦ by
    obtain ⟨z, hzF⟩ := hF_conn.nonempty
    exact Set.disjoint_left.mp (hH_dich j).2 (hHj hzF) (hHjm hzF)
  have h_find_base : ∀ b ≤ m, F ⊆ H b → ¬ (F ⊆ H (b + m)) →
      ∃ j < 2 * m, F ⊆ H j ∧ ¬ (F ⊆ H (j + 1)) := fun b hb_le hb hbm ↦ by
    have hex : ∃ d, ¬ (F ⊆ H (b + d)) := ⟨m, hbm⟩
    let d := Nat.find hex
    have hd_not : ¬ (F ⊆ H (b + d)) := Nat.find_spec hex
    have hd_le : d ≤ m := Nat.find_min' hex hbm
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      rw [hd0', add_zero] at hd_not; exact hd_not hb
    have hj_sub : F ⊆ H (b + (d - 1)) := by
      by_contra hnot; have hle := Nat.find_min' hex hnot; omega
    refine ⟨b + (d - 1), by omega, hj_sub, ?_⟩
    rwa [show b + (d - 1) + 1 = b + d by omega]
  have h_find : ∃ j < 2 * m, F ⊆ H j ∧ ¬ (F ⊆ H (j + 1)) := by
    by_cases h0 : F ⊆ H 0
    · exact h_find_base 0 (Nat.zero_le _) h0 (by simpa using hnot_both 0 h0)
    · refine h_find_base m le_rfl (by simpa using (hH_dich 0).1.resolve_left h0) ?_
      rw [← two_mul, show (2 * m : ℕ) = 0 + 2 * m by omega, hH_per 0]; exact h0
  obtain ⟨j, hj_lt, hj_sub, hj1_not⟩ := h_find
  have hj_opp : F ⊆ H (j + m + 1) := by
    have hdisj := (hH_dich (j + 1)).1
    rw [show j + 1 + m = j + m + 1 by omega] at hdisj
    exact hdisj.resolve_left hj1_not
  let i : Fin (2 * m) := ⟨j, hj_lt⟩
  have hF_reg : F ⊆ circleRegion x i := fun z hzF ↦ by
    rw [circleRegion_def]
    refine ⟨hj_sub hzF, ?_⟩
    have hmem : z ∈ H (j + m + 1) := hj_opp hzF
    dsimp only [H] at hmem
    rwa [show j + m + 1 + m = j + 2 * m + 1 by omega] at hmem
  have hxi_pos : 0 < x i := by
    rcases eq_or_lt_of_le (hnn i) with hxi0 | hxi_pos
    · exfalso; obtain ⟨z, hzF⟩ := hF_conn.nonempty
      have hz_reg := hF_reg hzF
      rw [circleRegion_eq_empty_of_zero hx hxi0.symm] at hz_reg
      exact hz_reg
    · exact hxi_pos
  exact ⟨i, hxi_pos, hF_reg⟩

private lemma det2_diff_pos_of_mem_halfDisk_opp {t₁ t₂ : ℝ} (h₁ : t₁ < t₂) (h₂ : t₂ < t₁ + 1)
    {z w : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ halfDisk t₁ t₂) (hw : w ∈ halfDisk t₂ (t₁ + 1)) :
    0 < det2 (circlePt t₁ - circlePt t₂) (z - w) := by
  have hz' := (mem_halfDisk_iff_of_lt h₁ h₂).mp hz
  have hlt := det2_opp_lt_zero h₁ h₂ hw
  rw [show z - w = (z - circlePt t₂) - (w - circlePt t₂) by abel, det2_sub_right]
  linarith [hz'.2]

private lemma convexHull_union_subset_halfDisk {a b : ℝ} {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A ⊆ halfDisk a b) (hB : B ⊆ halfDisk a b) :
    convexHull ℝ (A ∪ B) ⊆ halfDisk a b :=
  convexHull_min (Set.union_subset hA hB) (convex_halfDisk a b)

/-- In a nondegenerate 6-region circle arrangement (`p ∈ kkmSimplex (Fin 6)` with `∀ i, 0 < p i`),
no selection of subsets `S i ⊆ circleRegion p i` can make both the even triple
`{S 0, S 2, S 4}` and the odd triple `{S 1, S 3, S 5}` tight. -/
theorem not_both_tight_of_circleRegion_six {p : Fin 6 → ℝ} (hp : p ∈ kkmSimplex (Fin 6))
    (hp_pos : ∀ i, 0 < p i) {S : Fin 6 → Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ i, S i ⊆ circleRegion (m := 3) p i) :
    (convexHull ℝ (S 0 ∪ S 2) ∩ convexHull ℝ (S 0 ∪ S 4) ∩ convexHull ℝ (S 2 ∪ S 4)) = ∅ ∨
      (convexHull ℝ (S 1 ∪ S 3) ∩ convexHull ℝ (S 1 ∪ S 5) ∩ convexHull ℝ (S 3 ∪ S 5)) = ∅ := by
  let t : ℕ → ℝ := cumSum p
  let H : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ halfDisk (t j) (t (j + 3))
  have hH_per : ∀ j, H (j + 6) = H j := fun j ↦ by
    dsimp [H, t]; rw [show j + 6 + 3 = j + 3 + 6 by omega,
      cumSum_add_self_of_mem hp, cumSum_add_self_of_mem hp, halfDisk_add_one]
  have hH_opp : ∀ j, H (j + 3) = halfDisk (t (j + 3)) (t j + 1) := fun j ↦ by
    dsimp [H, t]; rw [show j + 3 + 3 = j + 6 by omega, cumSum_add_self_of_mem hp]
  have hS_reg : ∀ i : Fin 6, S i ⊆ H i.1 ∩ H (i.1 + 4) := fun i z hz ↦ hS i hz
  have h_even_sub :
      convexHull ℝ (S 0 ∪ S 2) ∩ convexHull ℝ (S 0 ∪ S 4) ∩ convexHull ℝ (S 2 ∪ S 4) ⊆
        H 0 ∩ H 4 ∩ H 2 :=
    Set.inter_subset_inter (Set.inter_subset_inter
      (convexHull_union_subset_halfDisk ((hS_reg 0).trans Set.inter_subset_left)
        ((hS_reg 2).trans (hH_per 0 ▸ Set.inter_subset_right)))
      (convexHull_union_subset_halfDisk ((hS_reg 0).trans Set.inter_subset_right)
        ((hS_reg 4).trans Set.inter_subset_left)))
      (convexHull_union_subset_halfDisk ((hS_reg 2).trans Set.inter_subset_left)
        ((hS_reg 4).trans (hH_per 2 ▸ Set.inter_subset_right)))
  have h_odd_sub :
      convexHull ℝ (S 1 ∪ S 3) ∩ convexHull ℝ (S 1 ∪ S 5) ∩ convexHull ℝ (S 3 ∪ S 5) ⊆
        H 1 ∩ H 5 ∩ H 3 :=
    Set.inter_subset_inter (Set.inter_subset_inter
      (convexHull_union_subset_halfDisk ((hS_reg 1).trans Set.inter_subset_left)
        ((hS_reg 3).trans (hH_per 1 ▸ Set.inter_subset_right)))
      (convexHull_union_subset_halfDisk ((hS_reg 1).trans Set.inter_subset_right)
        ((hS_reg 5).trans Set.inter_subset_left)))
      (convexHull_union_subset_halfDisk ((hS_reg 3).trans Set.inter_subset_left)
        ((hS_reg 5).trans (hH_per 3 ▸ Set.inter_subset_right)))
  by_contra hboth
  push Not at hboth
  obtain ⟨z, ⟨hz0, hz4⟩, hz2⟩ := hboth.1.mono h_even_sub
  obtain ⟨w, ⟨hw1, hw5⟩, hw3⟩ := hboth.2.mono h_odd_sub
  have ht_lt : ∀ a b : ℕ, a < b → t a < t b := fun _ _ hab ↦
    cumSum_strictMono (by decide) hp_pos hab
  have ht_sh : ∀ a, t (a + 3) < t a + 1 := fun a ↦ by
    rw [← cumSum_add_self_of_mem hp a]; exact ht_lt _ _ (by omega)
  let d₀ := circlePt (t 0) - circlePt (t 3)
  let d₁ := circlePt (t 1) - circlePt (t 4)
  let d₂ := circlePt (t 2) - circlePt (t 5)
  have hd₀_pos := det2_diff_pos_of_mem_halfDisk_opp (ht_lt 0 3 (by decide)) (ht_sh 0) hz0
    (hH_opp 0 ▸ hw3)
  have hd₂_pos := det2_diff_pos_of_mem_halfDisk_opp (ht_lt 2 5 (by decide)) (ht_sh 2) hz2
    (hH_opp 2 ▸ hw5)
  have hd₁_neg : det2 d₁ (z - w) < 0 := by
    have hpos := det2_diff_pos_of_mem_halfDisk_opp (ht_lt 1 4 (by decide)) (ht_sh 1) hw1
      (hH_opp 1 ▸ hz4)
    rw [show z - w = -(w - z) by abel, det2_neg_right]; linarith
  have hc01 : 0 < det2 d₀ d₁ :=
    det2_chords_pos (ht_lt 0 1 (by decide)) (ht_lt 1 3 (by decide)) (ht_lt 3 4 (by decide))
      (by rw [← cumSum_add_self_of_mem hp 0]; exact ht_lt 4 6 (by decide))
  have hc12 : 0 < det2 d₁ d₂ :=
    det2_chords_pos (ht_lt 1 2 (by decide)) (ht_lt 2 4 (by decide)) (ht_lt 4 5 (by decide))
      (by rw [← cumSum_add_self_of_mem hp 1]; exact ht_lt 5 7 (by decide))
  have hc20 : det2 d₂ d₀ < 0 := by
    have ht56 : t 5 < t 0 + 1 := by rw [← cumSum_add_self_of_mem hp 0]; exact ht_lt 5 6 (by decide)
    have hpos := det2_chords_pos (ht_lt 2 3 (by decide)) (ht_lt 3 5 (by decide))
      ht56 (by linarith [ht_lt 0 2 (by decide)])
    rw [circlePt_add_one] at hpos
    rw [show d₀ = -(circlePt (t 3) - circlePt (t 0)) by dsimp [d₀]; abel, det2_neg_right]
    linarith
  have hcramer := congrArg (fun u ↦ det2 u (z - w)) (det2_cramer d₀ d₁ d₂)
  simp only [det2_add_left, det2_smul_left, det2_zero_left] at hcramer
  linarith [mul_pos hc12 hd₀_pos, mul_pos_of_neg_of_neg hc20 hd₁_neg, mul_pos hc01 hd₂_pos]

/-- In a nondegenerate 4-region circle arrangement (`p ∈ kkmSimplex (Fin 4)` with `∀ i, 0 < p i`),
no selection of subsets `S i ⊆ circleRegion p i` admits a line transversal. -/
theorem not_line_transversal_of_circleRegion_four {p : Fin 4 → ℝ} (hp : p ∈ kkmSimplex (Fin 4))
    (hp_pos : ∀ i, 0 < p i) {S : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ i, S i ⊆ circleRegion (m := 2) p i) :
    ¬ ∃ (a v : EuclideanSpace ℝ (Fin 2)) (s : Fin 4 → ℝ), ∀ i, a + s i • v ∈ S i := by
  rintro ⟨a, v, s, hs⟩
  let t : ℕ → ℝ := cumSum p
  let H : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun j ↦ halfDisk (t j) (t (j + 2))
  have hH_per : ∀ j, H (j + 4) = H j := fun j ↦ by
    dsimp [H, t]; rw [show j + 4 + 2 = j + 2 + 4 by omega,
      cumSum_add_self_of_mem hp, cumSum_add_self_of_mem hp, halfDisk_add_one]
  have hH_opp : ∀ j, H (j + 2) = halfDisk (t (j + 2)) (t j + 1) := fun j ↦ by
    dsimp [H, t]; rw [show j + 2 + 2 = j + 4 by omega, cumSum_add_self_of_mem hp]
  have hz_reg : ∀ i : Fin 4, a + s i • v ∈ H i.1 ∩ H (i.1 + 3) := fun i ↦ hS i (hs i)
  have ht_lt : ∀ a b : ℕ, a < b → t a < t b := fun _ _ hab ↦
    cumSum_strictMono (by decide) hp_pos hab
  have ht02 : t 0 < t 2 := ht_lt 0 2 (by decide)
  have ht24 : t 2 < t 0 + 1 := by rw [← cumSum_add_self_of_mem hp 0]; exact ht_lt 2 4 (by decide)
  have ht13 : t 1 < t 3 := ht_lt 1 3 (by decide)
  have ht35 : t 3 < t 1 + 1 := by rw [← cumSum_add_self_of_mem hp 1]; exact ht_lt 3 5 (by decide)
  let d₀ := circlePt (t 0) - circlePt (t 2)
  let d₁ := circlePt (t 1) - circlePt (t 3)
  let α₀ := det2 d₀ (a - circlePt (t 2))
  let β₀ := det2 d₀ v
  let α₁ := det2 d₁ (a - circlePt (t 3))
  let β₁ := det2 d₁ v
  have hline : ∀ (u c : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      det2 u ((a + τ • v) - c) = det2 u (a - c) + τ * det2 u v := fun u c τ ↦ by
    rw [show (a + τ • v) - c = (a - c) + τ • v by abel, det2_add_right, det2_smul_right]
  have h0_pos : 0 < α₀ + s 0 * β₀ := by
    rw [← hline]; exact ((mem_halfDisk_iff_of_lt ht02 ht24).mp (hz_reg 0).1).2
  have h1_pos : 0 < α₀ + s 1 * β₀ := by
    have hz1 := (hz_reg 1).2; rw [show ((1 : Fin 4).1 + 3) = 0 + 4 by decide, hH_per 0] at hz1
    rw [← hline]; exact ((mem_halfDisk_iff_of_lt ht02 ht24).mp hz1).2
  have h2_neg : α₀ + s 2 * β₀ < 0 := by
    rw [← hline]; exact det2_opp_lt_zero ht02 ht24 (hH_opp 0 ▸ (hz_reg 2).1)
  have h3_neg : α₀ + s 3 * β₀ < 0 := by
    have hz3 := (hz_reg 3).2; rw [show ((3 : Fin 4).1 + 3) = 2 + 4 by decide, hH_per 2] at hz3
    rw [← hline]; exact det2_opp_lt_zero ht02 ht24 (hH_opp 0 ▸ hz3)
  have k1_pos : 0 < α₁ + s 1 * β₁ := by
    rw [← hline]; exact ((mem_halfDisk_iff_of_lt ht13 ht35).mp (hz_reg 1).1).2
  have k2_pos : 0 < α₁ + s 2 * β₁ := by
    have hz2 := (hz_reg 2).2; rw [show ((2 : Fin 4).1 + 3) = 1 + 4 by decide, hH_per 1] at hz2
    rw [← hline]; exact ((mem_halfDisk_iff_of_lt ht13 ht35).mp hz2).2
  have k0_neg : α₁ + s 0 * β₁ < 0 := by
    have hz0 := (hz_reg 0).2; rw [show ((0 : Fin 4).1 + 3) = 1 + 2 by decide] at hz0
    rw [← hline]; exact det2_opp_lt_zero ht13 ht35 (hH_opp 1 ▸ hz0)
  have k3_neg : α₁ + s 3 * β₁ < 0 := by
    rw [← hline]; exact det2_opp_lt_zero ht13 ht35 (hH_opp 1 ▸ (hz_reg 3).1)
  have hprod_pos : 0 < (s 1 - s 3) ^ 2 * (β₀ * β₁) := by
    convert mul_pos (show 0 < (s 1 - s 3) * β₀ by linarith)
      (show 0 < (s 1 - s 3) * β₁ by linarith) using 1; ring
  have hprod_neg : 0 < (s 0 - s 2) ^ 2 * (-(β₀ * β₁)) := by
    convert mul_pos (show 0 < (s 0 - s 2) * β₀ by linarith)
      (show 0 < (s 2 - s 0) * β₁ by linarith) using 1; ring
  have hβ_pos : 0 < β₀ * β₁ := pos_of_mul_pos_right hprod_pos (sq_nonneg _)
  have hβ_neg : 0 < -(β₀ * β₁) := pos_of_mul_pos_right hprod_neg (sq_nonneg _)
  linarith

end CircleRegions

end Papers.arxiv_2103_05565
