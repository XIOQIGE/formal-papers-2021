module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal TaŞ, Nihal Özgür, "A New
   Generalization of Rhoades' Condition", arXiv:2105.13129 (v1),
   https://arxiv.org/abs/2105.13129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13129.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

import TauCeti.Analysis.Normed.Lp.Reflexive
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic

/-!
# Counterexamples to Section 3 Claims on $S$-Chebyshev Centers and Convex-Hull Diameter

This module constructs and verifies the three concrete counterexample spaces, sets, and gauge
estimates demonstrating that the Section 3 geometric claims of Nihal Taş and Nihal Özgür,
*A New Generalization of Rhoades' Condition* (`arXiv:2105.13129v1`, Section 3), require
subadditivity of the symmetric gauge $\rho_S(x) = \Vert 0, x, -x \Vert$
(`SNormedSpace.IsSubadditiveSymmetricGauge`):

1. **Non-convexity of $S$-Chebyshev centers on $\mathbb{R}^2$**:
   On `E2 := EuclideanSpace ℝ (Fin 2)` equipped with the $S$-norm `S_nc` (whose symmetric gauge is
   two-sided equivalent to the Euclidean norm via `S_nc_symmGauge_norm_bounds`), the compact convex
   symmetric hexagon `hexA` satisfies `S_nc.symmGauge (0 - vec2 1 0) = 3` while every
   `x ∈ hexA` satisfies `S_nc.symmGauge (vec2 0 (1 / 10) - x) < 3` and
   `S_nc.symmGauge (vec2 0 (-(1 / 10)) - x) < 3`, refuting convexity of
   `S_nc.sChebyshevCenter hexA` (Proposition 3.1).
2. **Strict growth of $S$-diameter under convex hulls**:
   On `(Plane2, S_nc)`, the three-point set `B_diam := {vec2 0 0, vec2 1 (2 / 5), vec2 1 (-(2 /
   5))}`
   has all pairwise gauge distances `≤ 5 / 2`, while its convex hull contains `vec2 1 0` at gauge
   distance `3` from `vec2 0 0`, refuting $\delta^s(\mathrm{conv}(B)) = \delta^s(B)$ in the
   proof of Theorem 3.1.
3. **Emptiness of $S$-Chebyshev centers on $\ell^2(\mathbb{N})$**:
   On `L2 := lp (fun _ : ℕ ↦ ℝ) 2` equipped with the $S$-norm `S_emp` (satisfying
   `‖z‖ ≤ S_emp.symmGauge z ≤ 4 * ‖z‖` via `S_emp_symmGauge_bounds`), the closed, bounded,
   convex set `A_emp` satisfies
   `S_emp.symmGauge (uSeqEmp k - x) ≤ max 3 (4 * (1 - (1 / 4) * (1 - (1 / 2) ^ (k + 1))))` for
   all `x ∈ A_emp`, whereas every `u ∈ A_emp` has a vertex `x ∈ A_emp` (`e0L2` or `-e0L2`) with
   `3 < S_emp.symmGauge (u - x)`, refuting nonemptiness of `S_emp.sChebyshevCenter A_emp`
   (Proposition 3.1).
-/

public section

namespace Papers.arxiv_2105_13129

open Filter Set Topology

/-! ### General Bridge Lemma for $S$-Boundedness -/

section BridgeLemmas

/-- Uniform boundedness of `S.symmGauge` on `A` gives an explicit positive diameter bound
`S.snorm 0 (x - y) (y - x) < r` for all `x, y ∈ A`. -/
lemma exists_snorm_lt_of_symmGauge_le {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : SNormedSpace X) {A : Set X} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ A, S.symmGauge x ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, ∀ y ∈ A, S.snorm 0 (x - y) (y - x) < r := by
  refine ⟨3 * M + 1, by linarith, fun x hx y hy ↦ ?_⟩
  have h1 : S.snorm 0 (x - y) (y - x) = S.symmGauge (x + (-y)) := by
    have hneg : y - x = -(x + -y) := by abel
    rw [sub_eq_add_neg, hneg, S.symmGauge_apply]
  have h2 := S.symmGauge_add_le_two_mul x (-y)
  rw [S.symmGauge_neg] at h2
  have hx' := hbound x hx
  have hy' := hbound y hy
  linarith

end BridgeLemmas

/-! ### Counterexamples 1 & 3 Carrier: Non-Subadditive $S$-Norm on $\mathbb{R}^2$ -/

section PlanarCounterexamples

/-- Two-dimensional real Euclidean space $\mathbb{R}^2$. -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- Helper constructor for points `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def vec2 (a b : ℝ) : Plane2 :=
  WithLp.toLp 2 ![a, b]

@[simp]
lemma vec2_zero (a b : ℝ) : (vec2 a b) 0 = a := rfl

@[simp]
lemma vec2_one (a b : ℝ) : (vec2 a b) 1 = b := rfl

/-- Coordinate supremum norm $\Vert z \Vert_\infty = \max(|z_0|, |z_1|)$ on $\mathbb{R}^2$. -/
noncomputable def infNorm2 (z : Plane2) : ℝ := max |z 0| |z 1|

/-- Definitional unfolding of `infNorm2`. -/
lemma infNorm2_def (z : Plane2) : infNorm2 z = max |z 0| |z 1| := by unfold infNorm2; rfl

/-- Pointwise evaluation of `infNorm2`. -/
@[simp, grind =]
lemma infNorm2_apply (z : Plane2) : infNorm2 z = max |z 0| |z 1| := by unfold infNorm2; rfl

lemma infNorm2_nonneg (z : Plane2) : 0 ≤ infNorm2 z := le_max_of_le_left (abs_nonneg _)

lemma infNorm2_eq_zero_iff {z : Plane2} : infNorm2 z = 0 ↔ z = 0 := by
  rw [infNorm2_apply]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  ext i; fin_cases i
  · exact abs_nonpos_iff.mp ((le_max_left _ _).trans_eq h)
  · exact abs_nonpos_iff.mp ((le_max_right _ _).trans_eq h)

lemma infNorm2_smul (r : ℝ) (z : Plane2) : infNorm2 (r • z) = |r| * infNorm2 z := by
  simp only [infNorm2_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    mul_max_of_nonneg _ _ (abs_nonneg r)]

lemma infNorm2_add_le (x y : Plane2) : infNorm2 (x + y) ≤ infNorm2 x + infNorm2 y := by
  simp only [infNorm2_apply, PiLp.add_apply]
  refine max_le ?_ ?_
  · linarith [abs_add_le (x 0) (y 0), le_max_left |x 0| |x 1|, le_max_left |y 0| |y 1|]
  · linarith [abs_add_le (x 1) (y 1), le_max_right |x 0| |x 1|, le_max_right |y 0| |y 1|]

lemma infNorm2_neg (z : Plane2) : infNorm2 (-z) = infNorm2 z := by
  simp only [infNorm2_apply, PiLp.neg_apply, abs_neg]

lemma infNorm2_le_norm (z : Plane2) : infNorm2 z ≤ ‖z‖ := by
  rw [infNorm2_apply]
  exact max_le (by simpa using PiLp.norm_apply_le z 0) (by simpa using PiLp.norm_apply_le z 1)

lemma norm_le_two_mul_infNorm2 (z : Plane2) : ‖z‖ ≤ 2 * infNorm2 z := by
  rw [EuclideanSpace.norm_eq]
  have h0 : ‖z 0‖ ^ 2 ≤ (infNorm2 z) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (infNorm2_nonneg z)]; exact le_max_left _ _)
  have h1 : ‖z 1‖ ^ 2 ≤ (infNorm2 z) ^ 2 := by
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (infNorm2_nonneg z)]; exact le_max_right _ _)
  have hsum : ∑ i : Fin 2, ‖z i‖ ^ 2 ≤ (2 * infNorm2 z) ^ 2 := by
    rw [Fin.sum_univ_two]; nlinarith [sq_nonneg (infNorm2 z)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity [infNorm2_nonneg z], hsum⟩

/-- Piecewise-linear non-convex 1-homogeneous symmetric gauge term on $\mathbb{R}^2$:
$g(z) = \max(\Vert z \Vert_\infty, \frac{3}{2}(|z_0| - \frac{1}{2}|z_1|))$. -/
noncomputable def rotGauge2 (z : Plane2) : ℝ :=
  max (infNorm2 z) ((3 / 2 : ℝ) * (|z 0| - (1 / 2 : ℝ) * |z 1|))

/-- Definitional unfolding of `rotGauge2`. -/
lemma rotGauge2_def (z : Plane2) :
    rotGauge2 z = max (infNorm2 z) ((3 / 2 : ℝ) * (|z 0| - (1 / 2 : ℝ) * |z 1|)) := by
  unfold rotGauge2; rfl

/-- Pointwise evaluation of `rotGauge2`. -/
@[simp, grind =]
lemma rotGauge2_apply (z : Plane2) :
    rotGauge2 z = max (infNorm2 z) ((3 / 2 : ℝ) * (|z 0| - (1 / 2 : ℝ) * |z 1|)) := by
  unfold rotGauge2; rfl

lemma rotGauge2_nonneg (z : Plane2) : 0 ≤ rotGauge2 z := le_max_of_le_left (infNorm2_nonneg z)

lemma rotGauge2_neg (z : Plane2) : rotGauge2 (-z) = rotGauge2 z := by
  simp only [rotGauge2_apply, infNorm2_neg, PiLp.neg_apply, abs_neg]

lemma rotGauge2_smul (r : ℝ) (z : Plane2) : rotGauge2 (r • z) = |r| * rotGauge2 z := by
  rw [rotGauge2_apply, rotGauge2_apply, infNorm2_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
  have h : (3 / 2 : ℝ) * (|r| * |z 0| - (1 / 2 : ℝ) * (|r| * |z 1|)) =
      |r| * ((3 / 2 : ℝ) * (|z 0| - (1 / 2 : ℝ) * |z 1|)) := by ring
  rw [h, ← mul_max_of_nonneg _ _ (abs_nonneg r)]

/-- Two-sided equivalence `infNorm2 z ≤ rotGauge2 z ≤ (3 / 2) * infNorm2 z`. -/
lemma rotGauge2_bounds (z : Plane2) :
    infNorm2 z ≤ rotGauge2 z ∧ rotGauge2 z ≤ (3 / 2 : ℝ) * infNorm2 z := by
  rw [rotGauge2_apply]
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · linarith [infNorm2_nonneg z]
  · have h0 : |z 0| ≤ infNorm2 z := le_max_left _ _
    linarith [abs_nonneg (z 1)]

/-- Lipschitz-type subadditivity bound `rotGauge2 (a + b) ≤ rotGauge2 b + (9 / 4) * infNorm2 a`. -/
lemma rotGauge2_add_le (a b : Plane2) :
    rotGauge2 (a + b) ≤ rotGauge2 b + (9 / 4 : ℝ) * infNorm2 a := by
  rw [rotGauge2_apply]
  refine max_le ?_ ?_
  · have h1 := infNorm2_add_le a b
    have h2 : infNorm2 b ≤ rotGauge2 b := (rotGauge2_bounds b).1
    linarith [infNorm2_nonneg a]
  · have h0 : |(a + b) 0| ≤ |b 0| + |a 0| := by
      simpa [add_comm] using abs_add_le (a 0) (b 0)
    have h1 : |b 1| ≤ |(a + b) 1| + |a 1| := by
      have h := abs_sub_abs_le_abs_sub (b 1) (-a 1)
      simpa [sub_neg_eq_add, add_comm] using h
    have ha0 : |a 0| ≤ infNorm2 a := le_max_left _ _
    have ha1 : |a 1| ≤ infNorm2 a := le_max_right _ _
    have hb : (3 / 2 : ℝ) * (|b 0| - (1 / 2 : ℝ) * |b 1|) ≤ rotGauge2 b := by
      rw [rotGauge2_apply]
      exact le_max_right _ _
    linarith

/-- Strict bound `rotGauge2 z < 3 / 2` when `|z 0| ≤ 1` and `0 < z 1 ≤ 1 / 5`. -/
lemma rotGauge2_lt_three_halves_of_pos_second {z : Plane2}
    (hz0 : |z 0| ≤ 1) (hz1_pos : 0 < z 1) (hz1_le : z 1 ≤ 1 / 5) :
    rotGauge2 z < 3 / 2 := by
  rw [rotGauge2_apply, max_lt_iff]
  have hz1_abs : |z 1| = z 1 := abs_of_pos hz1_pos
  have hinf : infNorm2 z ≤ 1 := max_le hz0 (by linarith)
  refine ⟨by linarith, ?_⟩
  linarith

/-- Ternary $S$-norm function on $\mathbb{R}^2$ whose symmetric gauge fails subadditivity:
$\Vert u, v, w \Vert = \max(\frac{5}{2} \max(\Vert u \Vert_\infty, \Vert v \Vert_\infty,
\Vert w \Vert_\infty), g(v - w))$. -/
noncomputable def snormNonConvexR2 (u v w : Plane2) : ℝ :=
  max ((5 / 2 : ℝ) * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w))) (rotGauge2 (v - w))

/-- Definitional unfolding of `snormNonConvexR2`. -/
lemma snormNonConvexR2_def (u v w : Plane2) :
    snormNonConvexR2 u v w =
      max ((5 / 2 : ℝ) * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w))) (rotGauge2 (v - w)) := by
  unfold snormNonConvexR2; rfl

/-- Pointwise evaluation of `snormNonConvexR2`. -/
@[simp, grind =]
lemma snormNonConvexR2_apply (u v w : Plane2) :
    snormNonConvexR2 u v w =
      max ((5 / 2 : ℝ) * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w))) (rotGauge2 (v - w)) := by
  unfold snormNonConvexR2; rfl

/-- Genuine `SNormedSpace` instance on `Plane2` built from `snormNonConvexR2`. -/
noncomputable def S_nc : SNormedSpace Plane2 where
  snorm := snormNonConvexR2
  nonneg' u v w :=
    le_max_of_le_left (mul_nonneg (by norm_num) (le_max_of_le_left (infNorm2_nonneg u)))
  eq_zero_iff' u v w := by
    rw [snormNonConvexR2_apply]
    constructor
    · intro h
      have h1 : (5 / 2 : ℝ) * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w)) ≤ 0 :=
        (le_max_left _ _).trans_eq h
      have hmax : max (infNorm2 u) (max (infNorm2 v) (infNorm2 w)) ≤ 0 := by linarith
      have hu : infNorm2 u = 0 := le_antisymm ((le_max_left _ _).trans hmax) (infNorm2_nonneg u)
      have hv : infNorm2 v = 0 :=
        le_antisymm ((le_max_left _ _).trans ((le_max_right _ _).trans hmax)) (infNorm2_nonneg v)
      have hw : infNorm2 w = 0 :=
        le_antisymm ((le_max_right _ _).trans ((le_max_right _ _).trans hmax)) (infNorm2_nonneg w)
      exact ⟨infNorm2_eq_zero_iff.mp hu, infNorm2_eq_zero_iff.mp hv, infNorm2_eq_zero_iff.mp hw⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
  smul' r u v w := by
    simp only [snormNonConvexR2_apply, ← smul_sub, infNorm2_smul, rotGauge2_smul]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg r), ← mul_max_of_nonneg _ _ (abs_nonneg r)]
    have h5 : (5 / 2 : ℝ) * (|r| * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w))) =
        |r| * ((5 / 2 : ℝ) * max (infNorm2 u) (max (infNorm2 v) (infNorm2 w))) := by ring
    rw [h5, ← mul_max_of_nonneg _ _ (abs_nonneg r)]
  triangle' u v w u' v' w' := by
    set R1 := snormNonConvexR2 0 u w'
    set R2 := snormNonConvexR2 0 v u'
    set R3 := snormNonConvexR2 0 w v'
    have hR0 : ∀ a b : Plane2, 0 ≤ snormNonConvexR2 0 a b := fun a b ↦
      le_max_of_le_left (mul_nonneg (by norm_num) (le_max_of_le_left (infNorm2_nonneg 0)))
    have hleft : ∀ a b : Plane2, (5 / 2 : ℝ) * infNorm2 a ≤ snormNonConvexR2 0 a b := fun a b ↦
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (by norm_num)).trans
        (le_max_left _ _)
    have hright : ∀ a b : Plane2, (5 / 2 : ℝ) * infNorm2 b ≤ snormNonConvexR2 0 a b := fun a b ↦
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (by norm_num)).trans
        (le_max_left _ _)
    have hR1 : 0 ≤ R1 := hR0 u w'; have hR2 : 0 ≤ R2 := hR0 v u'; have hR3 : 0 ≤ R3 := hR0 w v'
    have hu : (5 / 2 : ℝ) * infNorm2 u ≤ R1 := hleft u w'
    have hw' : (5 / 2 : ℝ) * infNorm2 w' ≤ R1 := hright u w'
    have hv : (5 / 2 : ℝ) * infNorm2 v ≤ R2 := hleft v u'
    have hu' : (5 / 2 : ℝ) * infNorm2 u' ≤ R2 := hright v u'
    have hw : (5 / 2 : ℝ) * infNorm2 w ≤ R3 := hleft w v'
    have hv' : (5 / 2 : ℝ) * infNorm2 v' ≤ R3 := hright w v'
    have hrot3 : rotGauge2 (v' - w) ≤ R3 := by
      have h : rotGauge2 (w - v') ≤ R3 := le_max_right _ _
      rwa [← rotGauge2_neg, neg_sub] at h
    rw [snormNonConvexR2_apply]
    refine max_le ?_ ?_
    · have h1 : (5 / 2 : ℝ) * infNorm2 (u + u') ≤ R1 + R2 + R3 := by
        linarith [infNorm2_add_le u u']
      have h2 : (5 / 2 : ℝ) * infNorm2 (v + v') ≤ R1 + R2 + R3 := by
        linarith [infNorm2_add_le v v']
      have h3 : (5 / 2 : ℝ) * infNorm2 (w + w') ≤ R1 + R2 + R3 := by
        linarith [infNorm2_add_le w w']
      have hmax : max (infNorm2 (u + u')) (max (infNorm2 (v + v')) (infNorm2 (w + w'))) ≤
          (2 / 5 : ℝ) * (R1 + R2 + R3) :=
        max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
    · have hsub_eq : (v + v') - (w + w') = (v + (-w')) + (v' - w) := by abel
      have ha : (5 / 2 : ℝ) * infNorm2 (v + (-w')) ≤ R1 + R2 := by
        have h := infNorm2_add_le v (-w')
        rw [infNorm2_neg] at h
        linarith
      have hstep := rotGauge2_add_le (v + (-w')) (v' - w)
      rw [← hsub_eq] at hstep
      linarith

/-- Explicit formula for the symmetric gauge of `S_nc`:
`S_nc.symmGauge z = max ((5 / 2) * infNorm2 z) (2 * rotGauge2 z)`. -/
lemma S_nc_symmGauge (z : Plane2) :
    S_nc.symmGauge z = max ((5 / 2 : ℝ) * infNorm2 z) (2 * rotGauge2 z) := by
  rw [SNormedSpace.symmGauge_apply]
  change snormNonConvexR2 0 z (-z) = _
  rw [snormNonConvexR2_apply, infNorm2_neg, infNorm2_eq_zero_iff.mpr rfl]
  have hmax : max (0 : ℝ) (max (infNorm2 z) (infNorm2 z)) = infNorm2 z := by
    rw [max_self, max_eq_right (infNorm2_nonneg z)]
  have htwo : z - -z = (2 : ℝ) • z := by
    rw [sub_neg_eq_add, two_smul]
  rw [hmax, htwo, rotGauge2_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Two-sided equivalence between `S_nc.symmGauge` and both `infNorm2` and the Euclidean norm on
`Plane2`. -/
lemma S_nc_symmGauge_bounds (z : Plane2) :
    (5 / 2 : ℝ) * infNorm2 z ≤ S_nc.symmGauge z ∧ S_nc.symmGauge z ≤ 3 * infNorm2 z := by
  rw [S_nc_symmGauge]
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · linarith [infNorm2_nonneg z]
  · have hb := (rotGauge2_bounds z).2
    linarith

lemma S_nc_symmGauge_norm_bounds (z : Plane2) :
    (5 / 4 : ℝ) * ‖z‖ ≤ S_nc.symmGauge z ∧ S_nc.symmGauge z ≤ 3 * ‖z‖ := by
  have h1 := (S_nc_symmGauge_bounds z).1
  have h2 := (S_nc_symmGauge_bounds z).2
  have hn1 := norm_le_two_mul_infNorm2 z
  have hn2 := infNorm2_le_norm z
  exact ⟨by linarith, by linarith⟩

/-- The compact convex symmetric hexagon
$\mathrm{hexA} = \mathrm{conv}\{(\pm 1, 0), (\pm \tfrac{99}{100}, \pm \tfrac{1}{10})\}
\subset \mathbb{R}^2$. -/
noncomputable def hexA : Set Plane2 :=
  convexHull ℝ
    {vec2 1 0, vec2 (-1) 0, vec2 (99 / 100) (1 / 10), vec2 (-(99 / 100)) (1 / 10),
      vec2 (99 / 100) (-(1 / 10)), vec2 (-(99 / 100)) (-(1 / 10))}

lemma hexA_nonempty : hexA.Nonempty :=
  ⟨vec2 1 0, subset_convexHull ℝ _ (by simp)⟩

lemma hexA_convex : Convex ℝ hexA :=
  convex_convexHull ℝ _

lemma hexA_isCompact : IsCompact hexA := by
  have hfin :
      ({vec2 1 0, vec2 (-1) 0, vec2 (99 / 100) (1 / 10), vec2 (-(99 / 100)) (1 / 10),
          vec2 (99 / 100) (-(1 / 10)), vec2 (-(99 / 100)) (-(1 / 10))} : Set Plane2).Finite :=
    Set.toFinite _
  exact hfin.isCompact_convexHull (𝕜 := ℝ)

lemma zero_mem_hexA : (0 : Plane2) ∈ hexA := by
  have h1 : vec2 1 0 ∈ hexA := subset_convexHull ℝ _ (by simp)
  have h2 : vec2 (-1) 0 ∈ hexA := subset_convexHull ℝ _ (by simp)
  have hcomb := hexA_convex h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hzero : (1 / 2 : ℝ) • vec2 1 0 + (1 / 2 : ℝ) • vec2 (-1) 0 = 0 := by
    ext i
    fin_cases i <;> simp
  rwa [hzero] at hcomb

lemma uPlusHex_mem_hexA : vec2 0 (1 / 10) ∈ hexA := by
  have h1 : vec2 (99 / 100) (1 / 10) ∈ hexA := subset_convexHull ℝ _ (by simp)
  have h2 : vec2 (-(99 / 100)) (1 / 10) ∈ hexA := subset_convexHull ℝ _ (by simp)
  have hcomb := hexA_convex h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have heq : (1 / 2 : ℝ) • vec2 (99 / 100) (1 / 10) +
      (1 / 2 : ℝ) • vec2 (-(99 / 100)) (1 / 10) = vec2 0 (1 / 10) := by
    ext i
    fin_cases i <;> norm_num
  rwa [heq] at hcomb

private lemma neg_vec2 (a b : ℝ) : -(vec2 a b) = vec2 (-a) (-b) := by
  ext i
  fin_cases i <;> simp

lemma hexA_neg_mem {x : Plane2} (hx : x ∈ hexA) : -x ∈ hexA := by
  have hsub :
      ({vec2 1 0, vec2 (-1) 0, vec2 (99 / 100) (1 / 10), vec2 (-(99 / 100)) (1 / 10),
          vec2 (99 / 100) (-(1 / 10)), vec2 (-(99 / 100)) (-(1 / 10))} : Set Plane2) ⊆
        (fun y : Plane2 ↦ -y) ⁻¹' hexA := by
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · change -(vec2 1 0) ∈ hexA; rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
    · change -(vec2 (-1) 0) ∈ hexA; rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
    · change -(vec2 (99 / 100) (1 / 10)) ∈ hexA
      rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
    · change -(vec2 (-(99 / 100)) (1 / 10)) ∈ hexA
      rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
    · change -(vec2 (99 / 100) (-(1 / 10))) ∈ hexA
      rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
    · change -(vec2 (-(99 / 100)) (-(1 / 10))) ∈ hexA
      rw [neg_vec2]; norm_num; exact subset_convexHull ℝ _ (by simp)
  have hconv : Convex ℝ ((fun y : Plane2 ↦ -y) ⁻¹' hexA) :=
    hexA_convex.linear_preimage (-LinearMap.id)
  exact convexHull_min hsub hconv hx

/-- Coordinate bounds satisfied by every point of `hexA`:
`|x 0| ≤ 1`, `|x 1| ≤ 1 / 10`, and `|x 0| + (1 / 10) * |x 1| ≤ 1`. -/
lemma hexA_coord_bounds {x : Plane2} (hx : x ∈ hexA) :
    |x 0| ≤ 1 ∧ |x 1| ≤ 1 / 10 ∧ |x 0| + (1 / 10 : ℝ) * |x 1| ≤ 1 := by
  let S_box : Set Plane2 :=
    { y : Plane2 | |y 0| ≤ 1 ∧ |y 1| ≤ 1 / 10 ∧ |y 0| + (1 / 10 : ℝ) * |y 1| ≤ 1 }
  have hconv : Convex ℝ S_box := by
    intro a ha b hb u v hu hv huv
    have hcoord : ∀ i : Fin 2, |(u • a + v • b) i| ≤ u * |a i| + v * |b i| := fun i ↦ by
      simpa [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using abs_add_le (u * a i) (v * b i)
    refine ⟨?_, ?_, ?_⟩
    · have := hcoord 0; nlinarith [ha.1, hb.1]
    · have := hcoord 1; nlinarith [ha.2.1, hb.2.1]
    · have h0 := hcoord 0; have h1 := hcoord 1; nlinarith [ha.2.2, hb.2.2]
  have hsub :
      ({vec2 1 0, vec2 (-1) 0, vec2 (99 / 100) (1 / 10), vec2 (-(99 / 100)) (1 / 10),
          vec2 (99 / 100) (-(1 / 10)), vec2 (-(99 / 100)) (-(1 / 10))} : Set Plane2) ⊆ S_box := by
    intro v hv
    simp only [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by norm_num, by norm_num⟩
  exact convexHull_min hsub hconv hx

/-- At the origin `0 ∈ hexA`, the gauge distance to `vec2 1 0 ∈ hexA` equals `3`, while every
point of `hexA` lies at gauge distance `≤ 3` from `0`. -/
lemma S_nc_symmGauge_zero_e0 : S_nc.symmGauge ((0 : Plane2) - vec2 1 0) = 3 := by
  rw [zero_sub, S_nc.symmGauge_neg, S_nc_symmGauge, rotGauge2_apply, infNorm2_apply]
  norm_num

lemma S_nc_symmGauge_zero_sub_le {x : Plane2} (hx : x ∈ hexA) :
    S_nc.symmGauge ((0 : Plane2) - x) ≤ 3 := by
  rw [zero_sub, S_nc.symmGauge_neg]
  have hb := hexA_coord_bounds hx
  have hinf : infNorm2 x ≤ 1 := max_le hb.1 (by linarith [hb.2.1])
  linarith [(S_nc_symmGauge_bounds x).2]

/-- Every point `x ∈ hexA` lies at gauge distance strictly less than `3` from
`u_+ = vec2 0 (1 / 10) ∈ hexA` (and symmetrically from `u_- = vec2 0 (-(1 / 10)) ∈ hexA`). -/
lemma S_nc_symmGauge_uPlusHex_sub_lt {x : Plane2} (hx : x ∈ hexA) :
    S_nc.symmGauge (vec2 0 (1 / 10) - x) < 3 := by
  obtain ⟨hx0, hx1, hxsum⟩ := hexA_coord_bounds hx
  set z : Plane2 := vec2 0 (1 / 10) - x
  have hz0 : z 0 = -x 0 := by simp [z]
  have hz1 : z 1 = 1 / 10 - x 1 := by simp [z]
  have hz0_abs : |z 0| ≤ 1 := by simpa [hz0] using hx0
  have hz1_nonneg : 0 ≤ z 1 := by linarith [(abs_le.mp hx1).2]
  have hz1_le : z 1 ≤ 1 / 5 := by linarith [(abs_le.mp hx1).1]
  have hz1_abs : |z 1| ≤ 1 / 5 := by rwa [abs_of_nonneg hz1_nonneg]
  have hinf : infNorm2 z ≤ 1 := max_le hz0_abs (by linarith)
  rw [S_nc_symmGauge, max_lt_iff]
  refine ⟨by linarith, ?_⟩
  by_cases hcase : |z 0| ≤ 99 / 100
  · have hinf' : infNorm2 z ≤ 99 / 100 := max_le hcase (by linarith)
    linarith [(rotGauge2_bounds z).2]
  · push Not at hcase
    have hx0_gt : 99 / 100 < |x 0| := by simpa [hz0] using hcase
    have hx1_lt : |x 1| < 1 / 10 := by linarith
    have hz1_pos : 0 < z 1 := by linarith [(abs_lt.mp hx1_lt).2]
    linarith [rotGauge2_lt_three_halves_of_pos_second hz0_abs hz1_pos hz1_le]

/-- Three-point subset `B_diam ⊂ Plane2` whose convex hull has strictly larger $S$-diameter than
`B_diam` itself under `S_nc`. -/
noncomputable def B_diam : Set Plane2 :=
  {vec2 0 0, vec2 1 (2 / 5), vec2 1 (-(2 / 5))}

lemma B_diam_nonempty : B_diam.Nonempty :=
  ⟨vec2 0 0, by simp [B_diam]⟩

lemma midpoint_mem_convexHull_B_diam : vec2 1 0 ∈ convexHull ℝ B_diam := by
  have h1 : vec2 1 (2 / 5) ∈ convexHull ℝ B_diam :=
    subset_convexHull ℝ _ (by simp [B_diam])
  have h2 : vec2 1 (-(2 / 5)) ∈ convexHull ℝ B_diam :=
    subset_convexHull ℝ _ (by simp [B_diam])
  have hcomb := (convex_convexHull ℝ B_diam) h1 h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (1 / 2 : ℝ) • vec2 1 (2 / 5) + (1 / 2 : ℝ) • vec2 1 (-(2 / 5)) = vec2 1 0 := by
    ext i
    fin_cases i <;> norm_num
  rwa [heq] at hcomb

lemma zero_mem_convexHull_B_diam : vec2 0 0 ∈ convexHull ℝ B_diam :=
  subset_convexHull ℝ _ (by simp [B_diam])

lemma S_nc_symmGauge_B_diam_le {x y : Plane2} (hx : x ∈ B_diam) (hy : y ∈ B_diam) :
    S_nc.symmGauge (x - y) ≤ 5 / 2 := by
  have hnonneg : (0 : ℝ) ≤ 5 / 2 := by norm_num
  have hval_pos : S_nc.symmGauge (vec2 1 (2 / 5) - vec2 0 0) = 5 / 2 := by
    rw [S_nc_symmGauge, rotGauge2_apply, infNorm2_apply]
    norm_num
  have hval_neg : S_nc.symmGauge (vec2 1 (-(2 / 5)) - vec2 0 0) = 5 / 2 := by
    rw [S_nc_symmGauge, rotGauge2_apply, infNorm2_apply]
    norm_num
  have hval_diff : S_nc.symmGauge (vec2 1 (2 / 5) - vec2 1 (-(2 / 5))) = 2 := by
    rw [S_nc_symmGauge, rotGauge2_apply, infNorm2_apply]
    norm_num
  simp only [B_diam, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simpa [S_nc.symmGauge_eq_zero_iff.mpr rfl] using hnonneg
  · rw [← S_nc.symmGauge_neg, neg_sub, hval_pos]
  · rw [← S_nc.symmGauge_neg, neg_sub, hval_neg]
  · rw [hval_pos]
  · simpa [S_nc.symmGauge_eq_zero_iff.mpr rfl] using hnonneg
  · linarith
  · rw [hval_neg]
  · rw [← S_nc.symmGauge_neg, neg_sub]; linarith
  · simpa [S_nc.symmGauge_eq_zero_iff.mpr rfl] using hnonneg

lemma S_nc_symmGauge_B_diam_lt_convexHull_pair :
    (5 / 2 : ℝ) < S_nc.symmGauge (vec2 1 0 - vec2 0 0) := by
  have hdiff : vec2 1 0 - vec2 0 0 = vec2 1 0 := by ext i; fin_cases i <;> simp
  have heq : S_nc.symmGauge (vec2 1 0) = 3 := by
    rw [S_nc_symmGauge, rotGauge2_apply, infNorm2_apply]
    norm_num
  rw [hdiff, heq]
  norm_num

end PlanarCounterexamples

/-! ### Counterexample 2 Carrier: Empty $S$-Chebyshev Center on $\ell^2(\mathbb{N})$ -/

section HilbertCounterexample

/-- Separable real Hilbert sequence space $\ell^2(\mathbb{N})$. -/
abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- Coordinate supremum $\sup_{n \in \mathbb{N}} |z_n|$ on $\ell^2(\mathbb{N})$. -/
noncomputable def supCoord (z : L2) : ℝ :=
  ⨆ n : ℕ, |z n|

/-- Definitional unfolding of `supCoord`. -/
lemma supCoord_def (z : L2) : supCoord z = ⨆ n : ℕ, |z n| := by
  unfold supCoord; rfl

/-- Pointwise evaluation of `supCoord`. -/
@[simp, grind =]
lemma supCoord_apply (z : L2) : supCoord z = ⨆ n : ℕ, |z n| := by
  unfold supCoord; rfl

lemma bddAbove_abs_coord (z : L2) : BddAbove (range fun n : ℕ ↦ |z n|) := by
  refine ⟨‖z‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z n

lemma abs_coord_le_supCoord (z : L2) (n : ℕ) : |z n| ≤ supCoord z :=
  le_ciSup (bddAbove_abs_coord z) n

lemma supCoord_nonneg (z : L2) : 0 ≤ supCoord z :=
  (abs_nonneg (z 0)).trans (abs_coord_le_supCoord z 0)

lemma supCoord_le_norm (z : L2) : supCoord z ≤ ‖z‖ :=
  ciSup_le fun n ↦ by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num) z n

lemma supCoord_eq_zero_iff {z : L2} : supCoord z = 0 ↔ z = 0 := by
  constructor
  · intro h
    ext n
    have hn : |z n| ≤ 0 := (abs_coord_le_supCoord z n).trans_eq h
    exact abs_nonpos_iff.mp hn
  · rintro rfl
    simp

lemma supCoord_smul (r : ℝ) (z : L2) : supCoord (r • z) = |r| * supCoord z := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hrpos : 0 < |r| := abs_pos.mpr hr
    refine le_antisymm (ciSup_le fun n ↦ ?_) ((le_div_iff₀' hrpos).mp (ciSup_le fun n ↦ ?_))
    · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_supCoord z n) (abs_nonneg r)
    · rw [le_div_iff₀' hrpos]
      simpa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul] using
        abs_coord_le_supCoord (r • z) n

lemma supCoord_add_le (x y : L2) : supCoord (x + y) ≤ supCoord x + supCoord y :=
  ciSup_le fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply]
    linarith [abs_add_le (x n) (y n), abs_coord_le_supCoord x n, abs_coord_le_supCoord y n]

lemma supCoord_neg (z : L2) : supCoord (-z) = supCoord z :=
  le_antisymm (ciSup_le fun n ↦ by simpa using abs_coord_le_supCoord z n)
    (ciSup_le fun n ↦ by simpa using abs_coord_le_supCoord (-z) n)

/-- Weighted coupling supremum
$\sup_{n \in \mathbb{N}} \min(|z_0|, (1 - 2^{-(n+1)}) |z_{n+1}|)$ on $\ell^2(\mathbb{N})$. -/
noncomputable def supTail (z : L2) : ℝ :=
  ⨆ n : ℕ, min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|)

/-- Definitional unfolding of `supTail`. -/
lemma supTail_def (z : L2) :
    supTail z = ⨆ n : ℕ, min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|) := by
  unfold supTail; rfl

/-- Pointwise evaluation of `supTail`. -/
@[simp, grind =]
lemma supTail_apply (z : L2) :
    supTail z = ⨆ n : ℕ, min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|) := by
  unfold supTail; rfl

private lemma one_sub_half_pow_nonneg (n : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := by
  have h : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith

private lemma one_sub_half_pow_lt_one (n : ℕ) : 1 - (1 / 2 : ℝ) ^ (n + 1) < 1 := by
  have h : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

lemma bddAbove_tail_term (z : L2) :
    BddAbove (range fun n : ℕ ↦ min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|)) :=
  ⟨supCoord z, by rintro _ ⟨n, rfl⟩; exact (min_le_left _ _).trans (abs_coord_le_supCoord z 0)⟩

lemma tail_term_le_supTail (z : L2) (n : ℕ) :
    min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|) ≤ supTail z :=
  le_ciSup (bddAbove_tail_term z) n

lemma supTail_nonneg (z : L2) : 0 ≤ supTail z :=
  (le_min (abs_nonneg _) (mul_nonneg (one_sub_half_pow_nonneg 0) (abs_nonneg _))).trans
    (tail_term_le_supTail z 0)

lemma supTail_le_supCoord (z : L2) : supTail z ≤ supCoord z :=
  ciSup_le fun _ ↦ (min_le_left _ _).trans (abs_coord_le_supCoord z 0)

lemma supTail_smul (r : ℝ) (z : L2) : supTail (r • z) = |r| * supTail z := by
  by_cases hr : r = 0
  · subst hr; simp [supTail_apply]
  · have hrpos : 0 < |r| := abs_pos.mpr hr
    have hterm : ∀ n : ℕ,
        min |(r • z) 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |(r • z) (n + 1)|) =
          |r| * min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|) := fun n ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      rw [show (1 - (1 / 2 : ℝ) ^ (n + 1)) * (|r| * |z (n + 1)|) =
        |r| * ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|) by ring,
        mul_min_of_nonneg _ _ (abs_nonneg r)]
    refine le_antisymm (ciSup_le fun n ↦ ?_) ((le_div_iff₀' hrpos).mp (ciSup_le fun n ↦ ?_))
    · rw [hterm n]; exact mul_le_mul_of_nonneg_left (tail_term_le_supTail z n) (abs_nonneg r)
    · rw [le_div_iff₀' hrpos, ← hterm n]; exact tail_term_le_supTail (r • z) n

/-- Non-subadditive 1-homogeneous gauge term $f_{\mathrm{inf}}(z) = \mathrm{supCoord}(z) -
\frac{1}{2}\mathrm{supTail}(z)$ on $\ell^2(\mathbb{N})$. -/
noncomputable def fInf (z : L2) : ℝ := supCoord z - (1 / 2 : ℝ) * supTail z

/-- Definitional unfolding of `fInf`. -/
lemma fInf_def (z : L2) : fInf z = supCoord z - (1 / 2 : ℝ) * supTail z := by unfold fInf; rfl

/-- Pointwise evaluation of `fInf`. -/
@[simp, grind =]
lemma fInf_apply (z : L2) : fInf z = supCoord z - (1 / 2 : ℝ) * supTail z := by unfold fInf; rfl

lemma fInf_nonneg (z : L2) : 0 ≤ fInf z := by
  rw [fInf_apply]; linarith [supTail_le_supCoord z, supCoord_nonneg z]

lemma fInf_le_supCoord (z : L2) : fInf z ≤ supCoord z := by
  rw [fInf_apply]; linarith [supTail_nonneg z]

lemma fInf_smul (r : ℝ) (z : L2) : fInf (r • z) = |r| * fInf z := by
  rw [fInf_apply, fInf_apply, supCoord_smul, supTail_smul]; ring

/-- Lipschitz-type bound `fInf (a + b) ≤ fInf b + (3 / 2) * supCoord a`. -/
lemma fInf_add_le (a b : L2) : fInf (a + b) ≤ fInf b + (3 / 2 : ℝ) * supCoord a := by
  rw [fInf_apply, fInf_apply]
  have hsup := supCoord_add_le a b
  have htail : supTail b ≤ supTail (a + b) + supCoord a := by
    refine ciSup_le fun n ↦ ?_
    have h0 : |b 0| ≤ |(a + b) 0| + |a 0| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (b 0) (-a 0)
    have hn : |b (n + 1)| ≤ |(a + b) (n + 1)| + |a (n + 1)| := by
      simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (b (n + 1)) (-a (n + 1))
    have ha0 : |a 0| ≤ supCoord a := abs_coord_le_supCoord a 0
    have han : |a (n + 1)| ≤ supCoord a := abs_coord_le_supCoord a (n + 1)
    have hw0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := one_sub_half_pow_nonneg n
    have hw1 : 1 - (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := (one_sub_half_pow_lt_one n).le
    have htail_ab := tail_term_le_supTail (a + b) n
    rcases le_total |(a + b) 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |(a + b) (n + 1)|) with hle | hle
    · have hmin : |(a + b) 0| ≤ supTail (a + b) := by rwa [min_eq_left hle] at htail_ab
      exact (min_le_left _ _).trans (by linarith)
    · have hmin : (1 - (1 / 2 : ℝ) ^ (n + 1)) * |(a + b) (n + 1)| ≤ supTail (a + b) := by
        rwa [min_eq_right hle] at htail_ab
      have hprod : (1 - (1 / 2 : ℝ) ^ (n + 1)) * |b (n + 1)| ≤ supTail (a + b) + supCoord a := by
        nlinarith [abs_nonneg (a (n + 1)), supCoord_nonneg a]
      exact (min_le_right _ _).trans hprod
  linarith

/-- Ternary $S$-norm function on $\ell^2(\mathbb{N})$:
$\Vert u, v, w \Vert = \max(\max(\Vert u \Vert_2, \Vert v \Vert_2, \Vert w \Vert_2),
\max(3 \max(\mathrm{supCoord}(u), \mathrm{supCoord}(v), \mathrm{supCoord}(w)),
2\, f_{\mathrm{inf}}(v - w)))$. -/
noncomputable def snormEmptyL2 (u v w : L2) : ℝ :=
  max (max ‖u‖ (max ‖v‖ ‖w‖))
    (max (3 * max (supCoord u) (max (supCoord v) (supCoord w))) (2 * fInf (v - w)))

/-- Definitional unfolding of `snormEmptyL2`. -/
lemma snormEmptyL2_def (u v w : L2) :
    snormEmptyL2 u v w =
      max (max ‖u‖ (max ‖v‖ ‖w‖))
        (max (3 * max (supCoord u) (max (supCoord v) (supCoord w))) (2 * fInf (v - w))) := by
  unfold snormEmptyL2; rfl

/-- Pointwise evaluation of `snormEmptyL2`. -/
@[simp, grind =]
lemma snormEmptyL2_apply (u v w : L2) :
    snormEmptyL2 u v w =
      max (max ‖u‖ (max ‖v‖ ‖w‖))
        (max (3 * max (supCoord u) (max (supCoord v) (supCoord w))) (2 * fInf (v - w))) := by
  unfold snormEmptyL2; rfl

/-- Genuine `SNormedSpace` instance on `L2` built from `snormEmptyL2`. -/
noncomputable def S_emp : SNormedSpace L2 where
  snorm := snormEmptyL2
  nonneg' u v w :=
    le_max_of_le_left (le_max_of_le_left (norm_nonneg u))
  eq_zero_iff' u v w := by
    rw [snormEmptyL2_apply]
    constructor
    · intro h
      have hmax : max ‖u‖ (max ‖v‖ ‖w‖) ≤ 0 := (le_max_left _ _).trans_eq h
      have hu : ‖u‖ = 0 := le_antisymm ((le_max_left _ _).trans hmax) (norm_nonneg u)
      have hv : ‖v‖ = 0 :=
        le_antisymm ((le_max_left _ _).trans ((le_max_right _ _).trans hmax)) (norm_nonneg v)
      have hw : ‖w‖ = 0 :=
        le_antisymm ((le_max_right _ _).trans ((le_max_right _ _).trans hmax)) (norm_nonneg w)
      exact ⟨norm_eq_zero.mp hu, norm_eq_zero.mp hv, norm_eq_zero.mp hw⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp [fInf_apply, supTail_apply]
  smul' r u v w := by
    simp only [snormEmptyL2_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, supCoord_smul,
      fInf_smul]
    rw [← mul_max_of_nonneg _ _ (abs_nonneg r), ← mul_max_of_nonneg _ _ (abs_nonneg r),
      ← mul_max_of_nonneg _ _ (abs_nonneg r), ← mul_max_of_nonneg _ _ (abs_nonneg r)]
    have h3 : 3 * (|r| * max (supCoord u) (max (supCoord v) (supCoord w))) =
        |r| * (3 * max (supCoord u) (max (supCoord v) (supCoord w))) := by ring
    have h2 : 2 * (|r| * fInf (v - w)) = |r| * (2 * fInf (v - w)) := by ring
    rw [h3, h2, ← mul_max_of_nonneg _ _ (abs_nonneg r), ← mul_max_of_nonneg _ _ (abs_nonneg r)]
  triangle' u v w u' v' w' := by
    set R1 := snormEmptyL2 0 u w'
    set R2 := snormEmptyL2 0 v u'
    set R3 := snormEmptyL2 0 w v'
    have hR0 : ∀ a b : L2, 0 ≤ snormEmptyL2 0 a b := fun a b ↦
      le_max_of_le_left (le_max_of_le_left (norm_nonneg 0))
    have hnl : ∀ a b : L2, ‖a‖ ≤ snormEmptyL2 0 a b := fun a b ↦
      (le_max_of_le_right (le_max_left _ _)).trans (le_max_left _ _)
    have hnr : ∀ a b : L2, ‖b‖ ≤ snormEmptyL2 0 a b := fun a b ↦
      (le_max_of_le_right (le_max_right _ _)).trans (le_max_left _ _)
    have hsl : ∀ a b : L2, 3 * supCoord a ≤ snormEmptyL2 0 a b := fun a b ↦
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (by norm_num)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hsr : ∀ a b : L2, 3 * supCoord b ≤ snormEmptyL2 0 a b := fun a b ↦
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (by norm_num)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hR1 : 0 ≤ R1 := hR0 u w'
    have hR2 : 0 ≤ R2 := hR0 v u'
    have hR3 : 0 ≤ R3 := hR0 w v'
    have hu_n : ‖u‖ ≤ R1 := hnl u w'
    have hw'_n : ‖w'‖ ≤ R1 := hnr u w'
    have hv_n : ‖v‖ ≤ R2 := hnl v u'
    have hu'_n : ‖u'‖ ≤ R2 := hnr v u'
    have hw_n : ‖w‖ ≤ R3 := hnl w v'
    have hv'_n : ‖v'‖ ≤ R3 := hnr w v'
    have hu_s : 3 * supCoord u ≤ R1 := hsl u w'
    have hw'_s : 3 * supCoord w' ≤ R1 := hsr u w'
    have hv_s : 3 * supCoord v ≤ R2 := hsl v u'
    have hu'_s : 3 * supCoord u' ≤ R2 := hsr v u'
    have hw_s : 3 * supCoord w ≤ R3 := hsl w v'
    have hv'_s : 3 * supCoord v' ≤ R3 := hsr w v'
    have hf3 : 2 * fInf (v' - w) ≤ R3 := by
      have h : 2 * fInf (w - v') ≤ R3 := (le_max_right _ _).trans (le_max_right _ _)
      have hneg : fInf (v' - w) = fInf (w - v') := by
        have h1 : v' - w = (-1 : ℝ) • (w - v') := by simp [neg_sub]
        rw [h1, fInf_smul, abs_neg, abs_one, one_mul]
      rwa [hneg]
    rw [snormEmptyL2_apply]
    refine max_le ?_ (max_le ?_ ?_)
    · exact max_le ((norm_add_le u u').trans (by linarith))
        (max_le ((norm_add_le v v').trans (by linarith)) ((norm_add_le w w').trans (by linarith)))
    · have h1 : 3 * supCoord (u + u') ≤ R1 + R2 + R3 := by linarith [supCoord_add_le u u']
      have h2 : 3 * supCoord (v + v') ≤ R1 + R2 + R3 := by linarith [supCoord_add_le v v']
      have h3 : 3 * supCoord (w + w') ≤ R1 + R2 + R3 := by linarith [supCoord_add_le w w']
      have hmax : max (supCoord (u + u')) (max (supCoord (v + v')) (supCoord (w + w'))) ≤
          (R1 + R2 + R3) / 3 := max_le (by linarith) (max_le (by linarith) (by linarith))
      linarith
    · have hsub_eq : (v + v') - (w + w') = (v + (-w')) + (v' - w) := by abel
      have ha : 3 * supCoord (v + (-w')) ≤ R1 + R2 := by
        have h := supCoord_add_le v (-w')
        rw [supCoord_neg] at h
        linarith
      have hstep := fInf_add_le (v + (-w')) (v' - w)
      rw [← hsub_eq] at hstep
      linarith

/-- Explicit formula for the symmetric gauge of `S_emp`:
`S_emp.symmGauge z = max ‖z‖ (max (3 * supCoord z) (4 * fInf z))`. -/
lemma S_emp_symmGauge (z : L2) :
    S_emp.symmGauge z = max ‖z‖ (max (3 * supCoord z) (4 * fInf z)) := by
  rw [SNormedSpace.symmGauge_apply]
  change snormEmptyL2 0 z (-z) = _
  rw [snormEmptyL2_apply, norm_zero, norm_neg, supCoord_neg, supCoord_eq_zero_iff.mpr rfl]
  have hmax1 : max (0 : ℝ) (max ‖z‖ ‖z‖) = ‖z‖ := by
    rw [max_self, max_eq_right (norm_nonneg z)]
  have hmax2 : max (0 : ℝ) (max (supCoord z) (supCoord z)) = supCoord z := by
    rw [max_self, max_eq_right (supCoord_nonneg z)]
  have htwo : z - -z = (2 : ℝ) • z := by
    rw [sub_neg_eq_add, two_smul]
  rw [hmax1, hmax2, htwo, fInf_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- Two-sided equivalence between `S_emp.symmGauge` and the standard $\ell^2(\mathbb{N})$ norm
`‖z‖`. -/
lemma S_emp_symmGauge_bounds (z : L2) :
    ‖z‖ ≤ S_emp.symmGauge z ∧ S_emp.symmGauge z ≤ 4 * ‖z‖ := by
  have hsup := supCoord_le_norm z
  have hf := fInf_le_supCoord z
  rw [S_emp_symmGauge]
  refine ⟨le_max_left _ _, max_le (by linarith [norm_nonneg z]) (max_le ?_ ?_)⟩
  · linarith [norm_nonneg z]
  · linarith [norm_nonneg z]

/-- The closed, bounded, convex subset
$A_{\mathrm{emp}} = \{x \in \ell^2(\mathbb{N}) \mid |x_0| + \sum_{n=0}^{\infty} 2 |x_{n+1}|
\le 1 \text{ and } x_{n+1} \ge 0\ \forall n\}$. -/
def A_emp : Set L2 :=
  { x : L2 |
    Summable (fun n : ℕ ↦ |x (n + 1)|) ∧
      |x 0| + ∑' n : ℕ, 2 * |x (n + 1)| ≤ 1 ∧
      ∀ n : ℕ, 0 ≤ x (n + 1) }

lemma zero_mem_A_emp : (0 : L2) ∈ A_emp := by
  refine ⟨?_, ?_, fun _ ↦ le_rfl⟩
  · simp
  · simp

lemma A_emp_nonempty : A_emp.Nonempty :=
  ⟨0, zero_mem_A_emp⟩

lemma A_emp_convex : Convex ℝ A_emp := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx_sum, hx_le, hx_nonneg⟩ := hx
  obtain ⟨hy_sum, hy_le, hy_nonneg⟩ := hy
  have hterm_le : ∀ n : ℕ, |(a • x + b • y) (n + 1)| ≤ a * |x (n + 1)| + b * |y (n + 1)| := by
    intro n
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    calc
      |a * x (n + 1) + b * y (n + 1)| ≤ |a * x (n + 1)| + |b * y (n + 1)| := abs_add_le _ _
      _ = a * |x (n + 1)| + b * |y (n + 1)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hsum_comb : Summable (fun n : ℕ ↦ a * |x (n + 1)| + b * |y (n + 1)|) :=
    (hx_sum.mul_left a).add (hy_sum.mul_left b)
  refine ⟨?_, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_comb
  · have h0 : |(a • x + b • y) 0| ≤ a * |x 0| + b * |y 0| := by
      rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      calc
        |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
        _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hsum2 : Summable (fun n : ℕ ↦ 2 * |(a • x + b • y) (n + 1)|) :=
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_comb).mul_left 2
    have htsum_le : ∑' n : ℕ, 2 * |(a • x + b • y) (n + 1)| ≤
        a * (∑' n : ℕ, 2 * |x (n + 1)|) + b * (∑' n : ℕ, 2 * |y (n + 1)|) := by
      have hle' : ∀ n : ℕ, 2 * |(a • x + b • y) (n + 1)| ≤
          a * (2 * |x (n + 1)|) + b * (2 * |y (n + 1)|) := fun n ↦ by
        linarith [hterm_le n]
      have hs1 : Summable (fun n : ℕ ↦ a * (2 * |x (n + 1)|)) := (hx_sum.mul_left 2).mul_left a
      have hs2 : Summable (fun n : ℕ ↦ b * (2 * |y (n + 1)|)) := (hy_sum.mul_left 2).mul_left b
      have hmul1 : ∑' n : ℕ, a * (2 * |x (n + 1)|) = a * ∑' n : ℕ, 2 * |x (n + 1)| :=
        tsum_mul_left
      have hmul2 : ∑' n : ℕ, b * (2 * |y (n + 1)|) = b * ∑' n : ℕ, 2 * |y (n + 1)| :=
        tsum_mul_left
      calc
        ∑' n : ℕ, 2 * |(a • x + b • y) (n + 1)|
            ≤ ∑' n : ℕ, (a * (2 * |x (n + 1)|) + b * (2 * |y (n + 1)|)) :=
              hsum2.tsum_le_tsum hle' (hs1.add hs2)
        _ = (∑' n : ℕ, a * (2 * |x (n + 1)|)) + (∑' n : ℕ, b * (2 * |y (n + 1)|)) :=
              hs1.tsum_add hs2
        _ = a * (∑' n : ℕ, 2 * |x (n + 1)|) + b * (∑' n : ℕ, 2 * |y (n + 1)|) := by
              rw [hmul1, hmul2]
    nlinarith
  · intro n
    rw [lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx_nonneg n)) (mul_nonneg hb (hy_nonneg n))

/-- `A_emp` is topologically closed in `L2` (and hence $S$-closed in `(L2, S_emp)`). -/
lemma A_emp_isClosed : IsClosed A_emp := by
  rw [← isSeqClosed_iff_isClosed]
  intro xseq x hxseq htend
  have hcoord : ∀ m : ℕ, Tendsto (fun k ↦ xseq k m) atTop (𝓝 (x m)) := by
    intro m
    rw [Metric.tendsto_atTop] at htend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := lp.norm_apply_le_norm (by norm_num) (xseq k - x) m
    rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply] at h1
    exact lt_of_le_of_lt h1 (by simpa [dist_eq_norm] using hN k hk)
  have hnonneg : ∀ n : ℕ, 0 ≤ x (n + 1) := by
    intro n
    exact ge_of_tendsto' (hcoord (n + 1)) fun k ↦ (hxseq k).2.2 n
  have hsum_tend : ∀ s : Finset ℕ,
      Tendsto (fun k ↦ ∑ n ∈ s, 2 * |xseq k (n + 1)|) atTop (𝓝 (∑ n ∈ s, 2 * |x (n + 1)|)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (hcoord (a + 1)).abs).add ih
  have hpartial : ∀ N : ℕ, |x 0| + ∑ n ∈ Finset.range N, 2 * |x (n + 1)| ≤ 1 := by
    intro N
    have hlim : Tendsto (fun k ↦ |xseq k 0| + ∑ n ∈ Finset.range N, 2 * |xseq k (n + 1)|)
        atTop (𝓝 (|x 0| + ∑ n ∈ Finset.range N, 2 * |x (n + 1)|)) :=
      (hcoord 0).abs.add (hsum_tend (Finset.range N))
    refine le_of_tendsto' hlim fun k ↦ ?_
    obtain ⟨hsum_k, hle_k, _⟩ := hxseq k
    have hsum2_k : Summable (fun n : ℕ ↦ 2 * |xseq k (n + 1)|) := hsum_k.mul_left 2
    have hpart_k : ∑ n ∈ Finset.range N, 2 * |xseq k (n + 1)| ≤
        ∑' n : ℕ, 2 * |xseq k (n + 1)| :=
      hsum2_k.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
    linarith
  have hsum2 : Summable (fun n : ℕ ↦ 2 * |x (n + 1)|) := by
    refine summable_of_sum_range_le (fun n ↦ by positivity) (c := 1) fun N ↦ ?_
    linarith [hpartial N, abs_nonneg (x 0)]
  refine ⟨?_, ?_, hnonneg⟩
  · simpa using hsum2.mul_left (1 / 2 : ℝ)
  · have htsum : ∑' n : ℕ, 2 * |x (n + 1)| ≤ 1 - |x 0| :=
      Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun N ↦ by linarith [hpartial N]
    linarith

/-- Coordinate and $\ell^2$ norm bounds on every point of `A_emp`. -/
lemma A_emp_coord_bounds {x : L2} (hx : x ∈ A_emp) :
    |x 0| ≤ 1 ∧ (∀ n : ℕ, 2 * |x (n + 1)| ≤ 1 - |x 0|) ∧ ‖x‖ ≤ 1 := by
  obtain ⟨hsum, hle, _⟩ := hx
  have hsum2 : Summable (fun n : ℕ ↦ 2 * |x (n + 1)|) := hsum.mul_left 2
  have htsum_nonneg : 0 ≤ ∑' n : ℕ, 2 * |x (n + 1)| := tsum_nonneg fun _ ↦ by positivity
  have hx0 : |x 0| ≤ 1 := by linarith
  have hxn : ∀ n : ℕ, 2 * |x (n + 1)| ≤ 1 - |x 0| := by
    intro n
    have hterm : 2 * |x (n + 1)| ≤ ∑' m : ℕ, 2 * |x (m + 1)| :=
      hsum2.le_tsum n fun m _ ↦ by positivity
    linarith
  have hnorm : ‖x‖ ≤ 1 := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by simp
    rw [← Real.rpow_le_rpow_iff (norm_nonneg x) zero_le_one hp, Real.one_rpow,
      lp.norm_rpow_eq_tsum hp x]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs]
    refine Real.tsum_le_of_sum_range_le (fun m ↦ sq_nonneg _) fun N ↦ ?_
    cases N with
    | zero => simp
    | succ M =>
        rw [Finset.sum_range_succ']
        have htail : ∑ k ∈ Finset.range M, |x (k + 1)| ^ 2 ≤
            ∑ k ∈ Finset.range M, 2 * |x (k + 1)| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk1 : |x (k + 1)| ≤ 1 := by linarith [hxn k, abs_nonneg (x 0)]
          nlinarith [abs_nonneg (x (k + 1))]
        have h0sq : |x 0| ^ 2 ≤ |x 0| := by nlinarith [abs_nonneg (x 0)]
        have hpart : ∑ k ∈ Finset.range M, 2 * |x (k + 1)| ≤
            ∑' k : ℕ, 2 * |x (k + 1)| :=
          hsum2.sum_le_tsum (Finset.range M) fun k _ ↦ by positivity
        linarith
  exact ⟨hx0, hxn, hnorm⟩

/-- Minimizing sequence `uSeqEmp k = (1 / 2) • e_{k+1} ∈ A_emp` whose $S$-radii approach `3` from
above as `k → ∞`. -/
noncomputable def uSeqEmp (k : ℕ) : L2 :=
  (1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) 1

lemma uSeqEmp_mem (k : ℕ) : uSeqEmp k ∈ A_emp := by
  have h0 : uSeqEmp k 0 = 0 := by simp [uSeqEmp, lp.coeFn_smul]
  have hcoord : ∀ n : ℕ, uSeqEmp k (n + 1) = if n = k then 1 / 2 else 0 := by
    intro n
    simp only [uSeqEmp, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hs0 : (lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ)) (n + 1) = 0 :=
        @lp.single_apply_ne ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 (k + 1) (1 : ℝ) (n + 1)
          (Nat.succ_ne_succ_iff.mpr hnk)
      rw [hs0, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hnk)]
  have hsum_eq : ∀ n : ℕ, 2 * |uSeqEmp k (n + 1)| = if n = k then 1 else 0 := fun n ↦ by
    rw [hcoord n]; split_ifs <;> norm_num
  refine ⟨?_, ?_, fun n ↦ by rw [hcoord n]; split_ifs <;> norm_num⟩
  · have hs : Summable (fun n : ℕ ↦ if n = k then (1 / 2 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {k}) fun n hn ↦
        ite_eq_right_iff.mpr fun hnk ↦ False.elim (hn (Finset.mem_singleton.mpr hnk))
    exact hs.congr fun n ↦ by rw [hcoord n]; split_ifs <;> norm_num
  · rw [h0, abs_zero, zero_add]
    have hts : ∑' n : ℕ, 2 * |uSeqEmp k (n + 1)| = ∑' n : ℕ, if n = k then (1 : ℝ) else 0 := by
      congr 1; ext n; exact hsum_eq n
    rw [hts, tsum_ite_eq]

/-- Uniform radial upper bound for `uSeqEmp k` over all `x ∈ A_emp`. -/
lemma S_emp_symmGauge_uSeqEmp_sub_le (k : ℕ) {x : L2} (hx : x ∈ A_emp) :
    S_emp.symmGauge (uSeqEmp k - x) ≤
      max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)))) := by
  obtain ⟨hx0, hxn, hxnorm⟩ := A_emp_coord_bounds hx
  have hx_nonneg : ∀ n : ℕ, 0 ≤ x (n + 1) := hx.2.2
  set z : L2 := uSeqEmp k - x
  have hu_norm : ‖uSeqEmp k‖ = 1 / 2 := by
    rw [uSeqEmp, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 (k + 1) (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
    rw [hsingle, mul_one]
  have hznorm : ‖z‖ ≤ 3 := by have h1 : ‖z‖ ≤ ‖uSeqEmp k‖ + ‖x‖ := norm_sub_le _ _; linarith
  have hz0 : |z 0| = |x 0| := by
    have h0 : uSeqEmp k 0 = 0 := by simp [uSeqEmp, lp.coeFn_smul]
    change |uSeqEmp k 0 - x 0| = |x 0|; rw [h0, zero_sub, abs_neg]
  have hzk : z (k + 1) = 1 / 2 - x (k + 1) := by
    change uSeqEmp k (k + 1) - x (k + 1) = 1 / 2 - x (k + 1)
    have h1 : uSeqEmp k (k + 1) = 1 / 2 := by simp [uSeqEmp, lp.coeFn_smul]
    rw [h1]
  have hz_tail_le : ∀ n : ℕ, |z (n + 1)| ≤ 1 / 2 := by
    intro n
    by_cases hnk : n = k
    · subst hnk
      have hk1 : 0 ≤ x (n + 1) := hx_nonneg n
      have hk2 : x (n + 1) ≤ 1 / 2 := by
        have := hxn n; rw [abs_of_nonneg hk1] at this; linarith [abs_nonneg (x 0)]
      rw [hzk]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hne : n + 1 ≠ k + 1 := Nat.succ_ne_succ_iff.mpr hnk
      have hu0 : uSeqEmp k (n + 1) = 0 := by
        simp [uSeqEmp, lp.coeFn_smul, Pi.single_eq_of_ne hne]
      have hz_eq : |z (n + 1)| = |x (n + 1)| := by
        change |uSeqEmp k (n + 1) - x (n + 1)| = |x (n + 1)|; rw [hu0, zero_sub, abs_neg]
      linarith [hxn n, abs_nonneg (x 0)]
  rw [S_emp_symmGauge]
  refine max_le (hznorm.trans (le_max_left _ _)) (max_le ?_ ?_)
  · have hsup1 : supCoord z ≤ 1 := ciSup_le fun m ↦ by
      cases m with | zero => linarith | succ n => linarith [hz_tail_le n]
    exact (by linarith : 3 * supCoord z ≤ 3).trans (le_max_left _ _)
  · by_cases hs : |x 0| ≤ 3 / 4
    · have hsup : supCoord z ≤ 3 / 4 := ciSup_le fun m ↦ by
        cases m with | zero => linarith | succ n => linarith [hz_tail_le n]
      exact (by linarith [fInf_le_supCoord z] : 4 * fInf z ≤ 3).trans (le_max_left _ _)
    · push Not at hs
      have hsup : supCoord z = |x 0| :=
        le_antisymm (ciSup_le fun m ↦ by
          cases m with | zero => rw [hz0] | succ n => linarith [hz_tail_le n])
          (by rw [← hz0]; exact abs_coord_le_supCoord z 0)
      have hxk_le : x (k + 1) ≤ (1 - |x 0|) / 2 := by
        have := hxn k; rw [abs_of_nonneg (hx_nonneg k)] at this; linarith
      have hzk_pos : 0 ≤ z (k + 1) := by linarith
      have hzk_ge : |x 0| / 2 ≤ z (k + 1) := by linarith
      have hzk_abs : |x 0| / 2 ≤ |z (k + 1)| := by rwa [abs_of_nonneg hzk_pos]
      have hw0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := one_sub_half_pow_nonneg k
      have hw1 : 1 - (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := (one_sub_half_pow_lt_one k).le
      have htail_ge : (1 - (1 / 2 : ℝ) ^ (k + 1)) * (|x 0| / 2) ≤ supTail z := by
        refine le_trans ?_ (tail_term_le_supTail z k)
        rw [hz0]
        exact le_min (by nlinarith [abs_nonneg (x 0)]) (mul_le_mul_of_nonneg_left hzk_abs hw0)
      have hfac_nonneg : 0 ≤ 1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by linarith
      have hf : 4 * fInf z ≤ 4 * (1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1))) := by
        rw [fInf_apply, hsup]; nlinarith
      exact hf.trans (le_max_right _ _)

/-- First basis vector $e_0 = \mathrm{lp.single}\ 2\ 0\ 1 \in A_{\mathrm{emp}}$ and its negation
$-e_0 \in A_{\mathrm{emp}}$. -/
noncomputable def e0L2 : L2 := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 1

lemma e0L2_mem_A_emp : e0L2 ∈ A_emp := by
  have h0 : e0L2 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have hn : ∀ n : ℕ, e0L2 (n + 1) = 0 := fun n ↦
    @lp.single_apply_ne ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 0 (1 : ℝ) (n + 1) (Nat.succ_ne_zero n)
  exact ⟨by simp [hn], by simp [h0, hn], fun n ↦ by simp [hn n]⟩

lemma neg_e0L2_mem_A_emp : -e0L2 ∈ A_emp := by
  have h0 : (-e0L2) 0 = -1 := by simp [e0L2]
  have hn : ∀ n : ℕ, (-e0L2) (n + 1) = 0 := fun n ↦ by
    have he : e0L2 (n + 1) = 0 :=
      @lp.single_apply_ne ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 0 (1 : ℝ) (n + 1) (Nat.succ_ne_zero n)
    change -e0L2 (n + 1) = 0; rw [he, neg_zero]
  exact ⟨by simp [hn], by simp [h0, hn], fun n ↦ by simp [hn n]⟩

private lemma S_emp_symmGauge_sub_basis_gt {u v : L2} (hu : u ∈ A_emp)
    (hv0 : |u 0 - v 0| = 1 + |u 0|) (hvn : ∀ n : ℕ, v (n + 1) = 0) :
    (3 : ℝ) < S_emp.symmGauge (u - v) := by
  obtain ⟨hu_sum, hu_le, hu_nonneg⟩ := hu
  obtain ⟨_, hun_le, _⟩ := A_emp_coord_bounds ⟨hu_sum, hu_le, hu_nonneg⟩
  set z : L2 := u - v
  have hz0_abs : |z 0| = 1 + |u 0| := hv0
  have hzn : ∀ n : ℕ, |z (n + 1)| = |u (n + 1)| := fun n ↦ by
    change |u (n + 1) - v (n + 1)| = |u (n + 1)|; rw [hvn n, sub_zero]
  have hsup : supCoord z = 1 + |u 0| := by
    refine le_antisymm (ciSup_le fun m ↦ ?_) (by rw [← hz0_abs]; exact abs_coord_le_supCoord z 0)
    cases m with
    | zero => rw [hz0_abs]
    | succ n => rw [hzn n]; linarith [hun_le n, abs_nonneg (u 0)]
  let a : ℕ → ℝ := fun n ↦ min |z 0| ((1 - (1 / 2 : ℝ) ^ (n + 1)) * |z (n + 1)|)
  have ha0 : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    le_min (abs_nonneg _) (mul_nonneg (one_sub_half_pow_nonneg n) (abs_nonneg _))
  have ha_lt : ∀ n : ℕ, a n < 1 / 2 := by
    intro n; dsimp only [a]; refine lt_of_le_of_lt (min_le_right _ _) ?_; rw [hzn n]
    have hw0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := one_sub_half_pow_nonneg n
    have hw1 : 1 - (1 / 2 : ℝ) ^ (n + 1) < 1 := one_sub_half_pow_lt_one n
    have h1 : (1 - (1 / 2 : ℝ) ^ (n + 1)) * |u (n + 1)| ≤
        (1 - (1 / 2 : ℝ) ^ (n + 1)) * ((1 - |u 0|) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hun_le n]) hw0
    have h2 : (1 - (1 / 2 : ℝ) ^ (n + 1)) * ((1 - |u 0|) / 2) ≤
        (1 - (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u 0)]) hw0
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    squeeze_zero ha0 (fun n ↦ (min_le_right _ _).trans (by
      rw [hzn n]; exact mul_le_of_le_one_left (abs_nonneg _) (one_sub_half_pow_lt_one n).le))
      hu_sum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tendsto) (1 / 4) (by norm_num)
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ a
  have hM_lt : M < 1 / 2 := (Finset.sup'_lt_iff _).mpr fun n _ ↦ ha_lt n
  have hsupTail_le : supTail z ≤ max M (1 / 4) := by
    refine ciSup_le fun n ↦ ?_
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (le_max_left _ _)
    · push Not at hn; have hd := hN n hn.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 n)] at hd
      exact hd.le.trans (le_max_right _ _)
  have hsupTail_lt : supTail z < 1 / 2 := lt_of_le_of_lt hsupTail_le (max_lt hM_lt (by norm_num))
  rw [S_emp_symmGauge, lt_max_iff]; right; rw [lt_max_iff]; right
  rw [fInf_apply, hsup]; linarith [abs_nonneg (u 0)]

/-- Strict radial lower bound: for every `u ∈ A_emp`, either `x = -e0L2` or `x = e0L2` lies in
`A_emp` at gauge distance strictly greater than `3` from `u`. -/
lemma S_emp_symmGauge_u_sub_vertex_gt {u : L2} (hu : u ∈ A_emp) :
    ∃ x ∈ A_emp, (3 : ℝ) < S_emp.symmGauge (u - x) := by
  by_cases hsign : 0 ≤ u 0
  · refine ⟨-e0L2, neg_e0L2_mem_A_emp, S_emp_symmGauge_sub_basis_gt hu ?_ fun n ↦ ?_⟩
    · have h0 : (-e0L2) 0 = -1 := by simp [e0L2]
      rw [h0, sub_neg_eq_add, abs_of_nonneg (by linarith), abs_of_nonneg hsign]; ring
    · have he : e0L2 (n + 1) = 0 :=
        @lp.single_apply_ne ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 0 (1 : ℝ) (n + 1) (Nat.succ_ne_zero n)
      change -e0L2 (n + 1) = 0; rw [he, neg_zero]
  · push Not at hsign
    refine ⟨e0L2, e0L2_mem_A_emp, S_emp_symmGauge_sub_basis_gt hu ?_ fun n ↦ ?_⟩
    · have h0 : e0L2 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
      rw [h0, abs_of_neg (by linarith), abs_of_neg hsign]; ring
    · exact @lp.single_apply_ne ℕ (fun _ : ℕ ↦ ℝ) _ _ 2 0 (1 : ℝ) (n + 1) (Nat.succ_ne_zero n)

end HilbertCounterexample

/-! ### Top-Level Section 3 Counterexample Theorems -/

section TopLevelCounterexamples

private def GaugeCarrier {E : Type*} [AddCommGroup E] [Module ℝ E] (_S : SNormedSpace E) :
    Type _ := E

private noncomputable instance instNormedAddCommGroupGaugeCarrier {E : Type*} [AddCommGroup E]
    [Module ℝ E] (S : SNormedSpace E) : NormedAddCommGroup (GaugeCarrier S) :=
  S.canonicalNormedAddCommGroup

private noncomputable instance instNormedSpaceGaugeCarrier {E : Type*} [AddCommGroup E]
    [Module ℝ E] (S : SNormedSpace E) : NormedSpace ℝ (GaugeCarrier S) :=
  S.canonicalNormedSpace

private def AmbientCarrier {E : Type*} [AddCommGroup E] [Module ℝ E] (_S : SNormedSpace E) :
    Type _ := E

private instance instAddCommGroupAmbientCarrier {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : SNormedSpace E) : AddCommGroup (AmbientCarrier S) := ‹AddCommGroup E›

private instance instModuleAmbientCarrier {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : SNormedSpace E) : Module ℝ (AmbientCarrier S) := ‹Module ℝ E›

private def toGauge {E : Type*} [AddCommGroup E] [Module ℝ E] (S : SNormedSpace E) (x : E) :
    GaugeCarrier S := x

private def ofGauge {E : Type*} [AddCommGroup E] [Module ℝ E] (S : SNormedSpace E)
    (x : GaugeCarrier S) : E := x

private def toAmb {E : Type*} [AddCommGroup E] [Module ℝ E] (S : SNormedSpace E) (x : E) :
    AmbientCarrier S := x

private def ofAmb {E : Type*} [AddCommGroup E] [Module ℝ E] (S : SNormedSpace E)
    (x : AmbientCarrier S) : E := x

private noncomputable instance instNormedAddCommGroupAmbientCarrier {E : Type*} [AddCommGroup E]
    [Module ℝ E] (S : SNormedSpace E) : NormedAddCommGroup (AmbientCarrier S) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := S.canonicalNormVal
      map_zero' := S.canonicalNormVal_eq_zero_iff.mpr rfl
      add_le' := S.canonicalNormVal_add_le
      neg' := fun x ↦ by
        have h := S.canonicalNormVal_smul (-1) (ofAmb S x)
        rw [neg_one_smul, abs_neg, abs_one, one_mul] at h
        exact h
      eq_zero_of_map_eq_zero' := fun _ h ↦ S.canonicalNormVal_eq_zero_iff.mp h }

private noncomputable instance instNormedSpaceAmbientCarrier {E : Type*} [AddCommGroup E]
    [Module ℝ E] (S : SNormedSpace E) : NormedSpace ℝ (AmbientCarrier S) where
  norm_smul_le r x := (S.canonicalNormVal_smul r x).le

private noncomputable def gaugeLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SNormedSpace E) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbound : ∀ x : E, c₁ * ‖x‖ ≤ S.symmGauge x ∧ S.symmGauge x ≤ c₂ * ‖x‖) :
    GaugeCarrier S ≃L[ℝ] E := by
  let iso : GaugeCarrier S ≃ᵢ AmbientCarrier S :=
    { toFun := fun x ↦ toAmb S (ofGauge S x)
      invFun := fun x ↦ toGauge S (ofAmb S x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        have hd1 : @dist (GaugeCarrier S) _ x y = S.canonicalNormVal (ofGauge S x - ofGauge S y) :=
          S.canonicalNormedAddCommGroup_dist_eq (ofGauge S x) (ofGauge S y)
        have hd2 : @dist (AmbientCarrier S) _ (toAmb S (ofGauge S x)) (toAmb S (ofGauge S y)) =
            S.canonicalNormVal (ofGauge S x - ofGauge S y) := by
          rw [dist_eq_norm]; rfl
        rw [hd1, hd2] }
  let e₁ : GaugeCarrier S ≃L[ℝ] AmbientCarrier S :=
    iso.toRealLinearIsometryEquiv.toContinuousLinearEquiv
  let e₂ : AmbientCarrier S ≃L[ℝ] E :=
    { toFun := ofAmb S, invFun := toAmb S, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by
        let f : AmbientCarrier S →ₗ[ℝ] E :=
          { toFun := ofAmb S, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        refine AddMonoidHomClass.continuous_of_bound f (2 / c₁) fun x ↦ ?_
        have hhalf := S.half_symmGauge_le_canonicalNormVal (ofAmb S x)
        have hlow := (hbound (ofAmb S x)).1
        have hmul : c₁ * ‖f x‖ ≤ 2 * @norm (AmbientCarrier S) _ x := by
          change c₁ * ‖ofAmb S x‖ ≤ 2 * S.canonicalNormVal (ofAmb S x); linarith
        rw [div_mul_eq_mul_div, le_div_iff₀' hc₁]; linarith
      continuous_invFun := by
        let g : E →ₗ[ℝ] AmbientCarrier S :=
          { toFun := toAmb S, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        refine AddMonoidHomClass.continuous_of_bound g c₂ fun x ↦ ?_
        have hle := S.canonicalNormVal_le_symmGauge x
        have hup := (hbound x).2
        change S.canonicalNormVal x ≤ c₂ * ‖x‖; linarith }
  exact e₁.trans e₂

private lemma isReflexiveSBanach_of_norm_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : SNormedSpace E) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbound : ∀ x : E, c₁ * ‖x‖ ≤ S.symmGauge x ∧ S.symmGauge x ≤ c₂ * ‖x‖)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    S.IsReflexiveSBanach := by
  let e : GaugeCarrier S ≃L[ℝ] E := gaugeLinearEquiv S hc₁ hbound
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (GaugeCarrier S)) :=
    e.surjective_inclusionInDoubleDual_iff.mpr hrefl
  have hcomp : CompleteSpace (GaugeCarrier S) :=
    TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hsurj
  rw [S.isReflexiveSBanach_def]; exact ⟨hcomp, hsurj⟩

private lemma isSClosed_of_isClosed_of_norm_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : SNormedSpace E) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ x : E, c₁ * ‖x‖ ≤ S.symmGauge x) {A : Set E} (hclosed : IsClosed A) :
    S.IsSClosed A := by
  rw [S.isSClosed_def]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [S.mem_sClosure_iff]
    refine ⟨fun _ ↦ x, fun _ ↦ hx, S.sConvergesTo_iff.mpr fun ε hε ↦ ⟨0, fun _ _ ↦ ?_⟩⟩
    simpa [sub_self] using hε
  · rw [S.mem_sClosure_iff] at hx
    obtain ⟨xseq, hxseq, hconv⟩ := hx
    have htend : Tendsto xseq atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := S.sConvergesTo_iff.mp hconv (c₁ * ε) (mul_pos hc₁ hε)
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have h1 := hn₀ n hn
      have hsymm : S.snorm 0 (xseq n - x) (x - xseq n) = S.symmGauge (xseq n - x) := by
        rw [show x - xseq n = -(xseq n - x) by abel, S.symmGauge_apply]
      rw [hsymm] at h1; have h2 := hlow (xseq n - x); rw [dist_eq_norm]; nlinarith
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hxseq)

private lemma snorm_zero_sub_eq_symmGauge {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : SNormedSpace X) (u x : X) :
    S.snorm 0 (u - x) (x - u) = S.symmGauge (u - x) := by
  rw [show x - u = -(u - x) by abel, S.symmGauge_apply]

/-- `(Plane2, S_nc)` is a genuine reflexive $S$-Banach space (`SNormedSpace.IsReflexiveSBanach`). -/
theorem S_nc_isReflexiveSBanach : S_nc.IsReflexiveSBanach :=
  isReflexiveSBanach_of_norm_equiv S_nc (by norm_num) S_nc_symmGauge_norm_bounds
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- The symmetric hexagon `hexA` is $S$-closed in `(Plane2, S_nc)`. -/
theorem hexA_isSClosed : S_nc.IsSClosed hexA :=
  isSClosed_of_isClosed_of_norm_equiv S_nc (by norm_num)
    (fun x ↦ (S_nc_symmGauge_norm_bounds x).1) hexA_isCompact.isClosed

/-- The symmetric hexagon `hexA` is $S$-bounded in `(Plane2, S_nc)`. -/
theorem hexA_isSBounded : S_nc.IsSBounded hexA := by
  rw [S_nc.isSBounded_def]
  refine exists_snorm_lt_of_symmGauge_le S_nc (by norm_num : (0 : ℝ) ≤ 3) fun x hx ↦ ?_
  have hb := hexA_coord_bounds hx
  have hinf : infNorm2 x ≤ 1 := max_le hb.1 (by linarith [hb.2.1])
  linarith [(S_nc_symmGauge_bounds x).2]

private lemma S_nc_sRadius_hexA_bddAbove (u : Plane2) :
    BddAbove { d : ℝ | ∃ x ∈ hexA, d = S_nc.snorm 0 (u - x) (x - u) } := by
  refine ⟨2 * S_nc.symmGauge u + 6, ?_⟩
  rintro d ⟨x, hx, rfl⟩
  rw [snorm_zero_sub_eq_symmGauge, sub_eq_add_neg]
  have h1 := S_nc.symmGauge_add_le_two_mul u (-x); rw [S_nc.symmGauge_neg] at h1
  have hb := hexA_coord_bounds hx
  have hinf : infNorm2 x ≤ 1 := max_le hb.1 (by linarith [hb.2.1])
  have hx3 : S_nc.symmGauge x ≤ 3 := by linarith [(S_nc_symmGauge_bounds x).2]
  linarith

private lemma S_nc_sRadius_hexA_zero : S_nc.sRadius hexA 0 = 3 := by
  rw [S_nc.sRadius_def]
  refine le_antisymm ?_ (le_csSup (S_nc_sRadius_hexA_bddAbove 0)
    ⟨vec2 1 0, subset_convexHull ℝ _ (by simp), by
      rw [snorm_zero_sub_eq_symmGauge, S_nc_symmGauge_zero_e0]⟩)
  refine csSup_le ⟨3, vec2 1 0, subset_convexHull ℝ _ (by simp), by
    rw [snorm_zero_sub_eq_symmGauge, S_nc_symmGauge_zero_e0]⟩ ?_
  rintro d ⟨x, hx, rfl⟩; rw [snorm_zero_sub_eq_symmGauge]; exact S_nc_symmGauge_zero_sub_le hx

private lemma S_nc_sRadius_hexA_uPlus_lt : S_nc.sRadius hexA (vec2 0 (1 / 10)) < 3 := by
  let uPlus : Plane2 := vec2 0 (1 / 10)
  have hcont : Continuous (fun x : Plane2 ↦ S_nc.symmGauge (uPlus - x)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 6) fun x y ↦ ?_).continuous
    have hxy : S_nc.symmGauge (uPlus - x) ≤ S_nc.symmGauge (uPlus - y) + 6 * dist x y := by
      have h1 := S_nc.symmGauge_add_le_two_mul (y - x) (uPlus - y)
      have h2 := (S_nc_symmGauge_norm_bounds (y - x)).2
      rw [show (y - x) + (uPlus - y) = uPlus - x by abel] at h1
      rw [dist_eq_norm, norm_sub_rev]; linarith
    have hyx : S_nc.symmGauge (uPlus - y) ≤ S_nc.symmGauge (uPlus - x) + 6 * dist x y := by
      have h1 := S_nc.symmGauge_add_le_two_mul (x - y) (uPlus - x)
      have h2 := (S_nc_symmGauge_norm_bounds (x - y)).2
      rw [show (x - y) + (uPlus - x) = uPlus - y by abel] at h1
      rw [dist_eq_norm]; linarith
    rw [Real.dist_eq, abs_le]; simp only [NNReal.coe_ofNat]; exact ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hexA_isCompact.exists_isMaxOn hexA_nonempty hcont.continuousOn
  have hrad_le : S_nc.sRadius hexA uPlus ≤ S_nc.symmGauge (uPlus - x₀) := by
    rw [S_nc.sRadius_def]
    refine csSup_le ⟨S_nc.symmGauge (uPlus - uPlus), uPlus, uPlusHex_mem_hexA,
      (snorm_zero_sub_eq_symmGauge S_nc uPlus uPlus).symm⟩ ?_
    rintro d ⟨x, hx, rfl⟩; rw [snorm_zero_sub_eq_symmGauge]; exact hmax hx
  exact lt_of_le_of_lt hrad_le (S_nc_symmGauge_uPlusHex_sub_lt hx₀)

private lemma continuous_S_nc_sRadius_hexA : Continuous (S_nc.sRadius hexA) := by
  have hlip : ∀ u v : Plane2, S_nc.sRadius hexA u ≤ S_nc.sRadius hexA v + 6 * ‖u - v‖ := by
    intro u v; rw [S_nc.sRadius_def]
    refine csSup_le ⟨S_nc.symmGauge (u - 0), 0, zero_mem_hexA,
      (snorm_zero_sub_eq_symmGauge S_nc u 0).symm⟩ ?_
    rintro d ⟨x, hx, rfl⟩; rw [snorm_zero_sub_eq_symmGauge]
    have h1 := S_nc.symmGauge_add_le_two_mul (u - v) (v - x)
    have h2 := (S_nc_symmGauge_norm_bounds (u - v)).2
    have h3 : S_nc.symmGauge (v - x) ≤ S_nc.sRadius hexA v := by
      rw [S_nc.sRadius_def]
      exact le_csSup (S_nc_sRadius_hexA_bddAbove v)
        ⟨x, hx, (snorm_zero_sub_eq_symmGauge S_nc v x).symm⟩
    rw [show (u - v) + (v - x) = u - x by abel] at h1; linarith
  refine (LipschitzWith.of_dist_le_mul (K := 6) fun u v ↦ ?_).continuous
  rw [Real.dist_eq, abs_le]; simp only [NNReal.coe_ofNat]
  have huv := hlip u v; have hvu := hlip v u
  rw [norm_sub_rev] at hvu; rw [dist_eq_norm]; exact ⟨by linarith, by linarith⟩

private lemma S_nc_sRadius_hexA_neg (c : Plane2) :
    S_nc.sRadius hexA (-c) = S_nc.sRadius hexA c := by
  rw [S_nc.sRadius_def, S_nc.sRadius_def]; congr 1; ext d
  constructor <;> rintro ⟨x, hx, rfl⟩
  · refine ⟨-x, hexA_neg_mem hx, ?_⟩
    rw [snorm_zero_sub_eq_symmGauge, snorm_zero_sub_eq_symmGauge,
      show -c - x = -(c - -x) by abel, S_nc.symmGauge_neg]
  · refine ⟨-x, hexA_neg_mem hx, ?_⟩
    rw [snorm_zero_sub_eq_symmGauge, snorm_zero_sub_eq_symmGauge,
      show -c - -x = -(c - x) by abel, S_nc.symmGauge_neg]

/-- Counterexample 1 to Proposition 3.1: on the reflexive $S$-Banach space
`(Plane2, S_nc)`, the compact convex symmetric hexagon `hexA` has a non-convex
$S$-Chebyshev center. -/
theorem not_convex_sChebyshevCenter_hexA : ¬ Convex ℝ (S_nc.sChebyshevCenter hexA) := by
  intro hconv
  obtain ⟨c, hc_mem, hc_min⟩ :=
    hexA_isCompact.exists_isMinOn hexA_nonempty continuous_S_nc_sRadius_hexA.continuousOn
  have hrad_bdd : BddBelow { r : ℝ | ∃ u ∈ hexA, r = S_nc.sRadius hexA u } := by
    refine ⟨0, ?_⟩; rintro r ⟨u, _, rfl⟩
    rw [S_nc.sRadius_def]; exact Real.sSup_nonneg fun d ⟨x, _, h⟩ ↦ h ▸ S_nc.nonneg _ _ _
  have hcheb_eq : S_nc.sChebyshevRadius hexA = S_nc.sRadius hexA c := by
    rw [S_nc.sChebyshevRadius_def]
    exact le_antisymm (csInf_le hrad_bdd ⟨c, hc_mem, rfl⟩)
      (le_csInf ⟨S_nc.sRadius hexA c, c, hc_mem, rfl⟩ fun r ⟨u, hu, h⟩ ↦ h ▸ hc_min hu)
  have hc_center : c ∈ S_nc.sChebyshevCenter hexA :=
    S_nc.mem_sChebyshevCenter_iff.mpr ⟨hc_mem, hcheb_eq.symm⟩
  have hnegc_center : -c ∈ S_nc.sChebyshevCenter hexA :=
    S_nc.mem_sChebyshevCenter_iff.mpr
      ⟨hexA_neg_mem hc_mem, by rw [S_nc_sRadius_hexA_neg, hcheb_eq]⟩
  have hzero_mem : (0 : Plane2) ∈ S_nc.sChebyshevCenter hexA := by
    have hcomb := hconv hc_center hnegc_center
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • (-c) = 0 := by module
    rwa [hzero] at hcomb
  have hzero_rad : S_nc.sRadius hexA 0 = S_nc.sChebyshevRadius hexA :=
    (S_nc.mem_sChebyshevCenter_iff.mp hzero_mem).2
  have hcheb_le : S_nc.sChebyshevRadius hexA ≤ S_nc.sRadius hexA (vec2 0 (1 / 10)) := by
    rw [hcheb_eq]; exact hc_min uPlusHex_mem_hexA
  linarith [S_nc_sRadius_hexA_zero, S_nc_sRadius_hexA_uPlus_lt]

/-- Counterexample 3 to the proof of Theorem 3.1: on `(Plane2, S_nc)`, the three-point set
`B_diam` satisfies `S_nc.sDiam B_diam < S_nc.sDiam (convexHull ℝ B_diam)`. -/
theorem sDiam_B_diam_lt_sDiam_convexHull :
    S_nc.sDiam B_diam < S_nc.sDiam (convexHull ℝ B_diam) := by
  have hdiam_le : S_nc.sDiam B_diam ≤ 5 / 2 := by
    rw [S_nc.sDiam_def]
    refine csSup_le ⟨0, vec2 0 0, by simp [B_diam], vec2 0 0, by simp [B_diam], by simp⟩ ?_
    rintro d ⟨x, hx, y, hy, rfl⟩
    rw [snorm_zero_sub_eq_symmGauge]; exact S_nc_symmGauge_B_diam_le hx hy
  have hfin : ({vec2 0 0, vec2 1 (2 / 5), vec2 1 (-(2 / 5))} : Set Plane2).Finite := Set.toFinite _
  have hcomp_hull : IsCompact (convexHull ℝ B_diam) := hfin.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨R, hR⟩ := hcomp_hull.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg (vec2 0 0)).trans (hR (vec2 0 0) zero_mem_convexHull_B_diam)
  have hbdd_hull :
      BddAbove { d : ℝ | ∃ x ∈ convexHull ℝ B_diam, ∃ y ∈ convexHull ℝ B_diam,
        d = S_nc.snorm 0 (x - y) (y - x) } := by
    refine ⟨6 * R, ?_⟩; rintro d ⟨x, hx, y, hy, rfl⟩
    rw [snorm_zero_sub_eq_symmGauge]
    have h1 := (S_nc_symmGauge_norm_bounds (x - y)).2
    have h2 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hx' := hR x hx; have hy' := hR y hy; linarith
  have hdiam_ge : S_nc.symmGauge (vec2 1 0 - vec2 0 0) ≤ S_nc.sDiam (convexHull ℝ B_diam) := by
    rw [S_nc.sDiam_def]
    refine le_csSup hbdd_hull
      ⟨vec2 1 0, midpoint_mem_convexHull_B_diam, vec2 0 0, zero_mem_convexHull_B_diam,
        (snorm_zero_sub_eq_symmGauge S_nc (vec2 1 0) (vec2 0 0)).symm⟩
  linarith [S_nc_symmGauge_B_diam_lt_convexHull_pair]

/-- `(L2, S_emp)` is a genuine reflexive $S$-Banach space (`SNormedSpace.IsReflexiveSBanach`). -/
theorem S_emp_isReflexiveSBanach : S_emp.IsReflexiveSBanach :=
  isReflexiveSBanach_of_norm_equiv S_emp (c₁ := 1) (c₂ := 4) (by norm_num)
    (fun x ↦ ⟨by simpa using (S_emp_symmGauge_bounds x).1, (S_emp_symmGauge_bounds x).2⟩)
    (lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ENNReal) < 2) (by norm_num))

/-- The closed convex body `A_emp` is $S$-closed in `(L2, S_emp)`. -/
theorem A_emp_isSClosed : S_emp.IsSClosed A_emp :=
  isSClosed_of_isClosed_of_norm_equiv S_emp (c₁ := 1) (by norm_num)
    (fun x ↦ by simpa using (S_emp_symmGauge_bounds x).1) A_emp_isClosed

/-- The closed convex body `A_emp` is $S$-bounded in `(L2, S_emp)`. -/
theorem A_emp_isSBounded : S_emp.IsSBounded A_emp := by
  rw [S_emp.isSBounded_def]
  refine exists_snorm_lt_of_symmGauge_le S_emp (by norm_num : (0 : ℝ) ≤ 4) fun x hx ↦ ?_
  have hnorm := (A_emp_coord_bounds hx).2.2; linarith [(S_emp_symmGauge_bounds x).2]

private lemma S_emp_sRadius_A_emp_bddAbove (u : L2) :
    BddAbove { d : ℝ | ∃ x ∈ A_emp, d = S_emp.snorm 0 (u - x) (x - u) } := by
  refine ⟨4 * (‖u‖ + 1), ?_⟩; rintro d ⟨x, hx, rfl⟩
  rw [snorm_zero_sub_eq_symmGauge]
  have h1 := (S_emp_symmGauge_bounds (u - x)).2
  have h2 : ‖u - x‖ ≤ ‖u‖ + ‖x‖ := norm_sub_le u x
  have h3 := (A_emp_coord_bounds hx).2.2; linarith

/-- Counterexample 2 to Proposition 3.1: on the reflexive $S$-Banach space
`(L2, S_emp)`, the nonempty $S$-closed $S$-bounded convex set `A_emp` has empty $S$-Chebyshev
center. -/
theorem sChebyshevCenter_A_emp_eq_empty : S_emp.sChebyshevCenter A_emp = ∅ := by
  have hcheb_le : S_emp.sChebyshevRadius A_emp ≤ 3 := by
    have hrad_bdd : BddBelow { r : ℝ | ∃ u ∈ A_emp, r = S_emp.sRadius A_emp u } := by
      refine ⟨0, ?_⟩; rintro r ⟨u, _, rfl⟩
      rw [S_emp.sRadius_def]; exact Real.sSup_nonneg fun d ⟨x, _, h⟩ ↦ h ▸ S_emp.nonneg _ _ _
    have hseq_le : ∀ k : ℕ,
        S_emp.sChebyshevRadius A_emp ≤
          max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)))) := by
      intro k
      have h1 : S_emp.sChebyshevRadius A_emp ≤ S_emp.sRadius A_emp (uSeqEmp k) := by
        rw [S_emp.sChebyshevRadius_def]; exact csInf_le hrad_bdd ⟨uSeqEmp k, uSeqEmp_mem k, rfl⟩
      have h2 : S_emp.sRadius A_emp (uSeqEmp k) ≤
          max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)))) := by
        rw [S_emp.sRadius_def]
        refine csSup_le ⟨S_emp.symmGauge (uSeqEmp k - uSeqEmp k), uSeqEmp k, uSeqEmp_mem k,
          (snorm_zero_sub_eq_symmGauge S_emp (uSeqEmp k) (uSeqEmp k)).symm⟩ ?_
        rintro d ⟨x, hx, rfl⟩
        rw [snorm_zero_sub_eq_symmGauge]; exact S_emp_symmGauge_uSeqEmp_sub_le k hx
      exact h1.trans h2
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ'] using h0.const_mul (1 / 2 : ℝ)
    have hlim :
        Tendsto (fun k : ℕ ↦ max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)))))
          atTop (𝓝 (max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - 0))))) :=
      tendsto_const_nhds.max
        (tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))))
    have hlim3 : max (3 : ℝ) (4 * (1 - (1 / 4 : ℝ) * (1 - (0 : ℝ)))) = 3 := by norm_num
    rw [hlim3] at hlim; exact ge_of_tendsto' hlim hseq_le
  refine Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
  rw [S_emp.mem_sChebyshevCenter_iff] at hu
  obtain ⟨hu_mem, hu_rad⟩ := hu
  obtain ⟨x, hx, hgt⟩ := S_emp_symmGauge_u_sub_vertex_gt hu_mem
  have hle : S_emp.symmGauge (u - x) ≤ S_emp.sRadius A_emp u := by
    rw [S_emp.sRadius_def]
    exact le_csSup (S_emp_sRadius_A_emp_bddAbove u)
      ⟨x, hx, (snorm_zero_sub_eq_symmGauge S_emp u x).symm⟩
  linarith

end TopLevelCounterexamples

end Papers.arxiv_2105_13129
