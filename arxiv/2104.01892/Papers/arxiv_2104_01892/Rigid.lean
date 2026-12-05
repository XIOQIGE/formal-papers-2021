module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Chen, Robert Connelly, Anthony Nixon,
   Louis Theran, "Universal rigidity on the line, point order", arXiv:2104.01892,
   https://arxiv.org/abs/2104.01892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_01892.Basic
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexPolygonStress

import Mathlib.Algebra.Order.Star.Real

/-!
# Universally Rigid Realizations of the Triangular Prism and Chain Family

Formalization of the universally rigid and super-stable generic real-line realizations of the
triangular prism `triangularPrism` ($T$) and the infinite chain family `prismChainGraph k` ($G_k$)
from Sections 1 and 4 (``) of Bryan Chen, Robert Connelly, Anthony Nixon, and
Louis Theran, *Universal rigidity on the line, point order* (`arXiv:2104.01892v1`), formalized
under standard Lean axioms.

Formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without invoking the Gortler--Thurston theorem: following the First Proof, we construct an explicit
open $6$-parameter family of strictly convex Desargues planar realizations `prismDesarguesLift x`
projecting directly onto `lineConfig x` for any $x$ in the `1 / 100`-ball around
`prismRigidOrigin = ![0, 1, 2, 5, 6, 7]`, prove that each lift is super-stable by Connelly's
convex-polygon theorem (so orthogonal projection already proves universal rigidity as in the
Second Proof), and upgrade directly to super-stability in $\mathbb{R}^1$ via the rank-sum
stress-matrix kernel argument (`flatTriangleStress`), as well as extending inductively across the
entire chain family `prismChainGraph k`.

## Main declarations

* `Papers.arxiv_2104_01892.prismRigidOrigin`: base alternating prism coordinates
  `![0, 1, 2, 5, 6, 7]` on `Fin 6`.
* `Papers.arxiv_2104_01892.prismDesarguesLift`: explicit strictly convex Desargues planar
  realization $\hat{p}(x) \colon \mathrm{Fin}\,6 \to \mathbb{R}^2$ projecting to `lineConfig x`
  whose rungs `{0,1}`, `{2,3}`, `{4,5}` are parallel with slope $-3$.
* `Papers.arxiv_2104_01892.prismDesarguesLiftStress`: closed-form rational equilibrium stress
  $\hat{\omega}(x)$ on `(triangularPrism, prismDesarguesLift x)`, strictly positive on the
  $6$ convex-hull boundary edges and strictly negative on the $3$ interior edges.
* `Papers.arxiv_2104_01892.isSuperStable_prismDesarguesLift_of_ball`: super-stability and
  universal rigidity of `(triangularPrism, prismDesarguesLift x)` in $\mathbb{R}^2$ for all
  $x$ in the `1 / 100`-ball around `prismRigidOrigin`.
* `Papers.arxiv_2104_01892.isSuperStable_prism_of_ball`: super-stability and universal rigidity
  of `(triangularPrism, lineConfig x)` in $\mathbb{R}^1$ for every $x$ in the `1 / 100`-ball
  around `prismRigidOrigin` (proving openness in $\mathbb{R}^6$ and yielding generic configurations
  with `HasAlternatingPrismOrder` and `SameLineOrder`).
* `Papers.arxiv_2104_01892.exists_isGenericConfig_isSuperStable_prism`: existence of a
  $\mathbb{Q}$-generic real-line configuration `p : Fin 6 → EuclideanSpace ℝ (Fin 1)` satisfying
  `HasAlternatingPrismOrder p` (and matching `prismRigidOrigin`'s line order) that is super-stable
  and universally rigid.
* `Papers.arxiv_2104_01892.isSuperStable_prismChainGraph_of_ball` and
  `Papers.arxiv_2104_01892.exists_isGenericConfig_isSuperStable_prismChainGraph`: extension across
  all steps $k \in \mathbb{N}$ of `prismChainGraph k` preserving `HasChainOrder`,
  super-stability, and universal rigidity.

## Source correspondence

Corresponds to Section 4 (``, "Universally rigid example: first proof" and
"Universally rigid example: second proof", Figures 1 and 2) and the infinite-family remark in
Section 1 (``) of `icms.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2104_01892

open EuclideanGeometry

/-! ### Open-Ball Convex Desargues Lift and Equilibrium Stress -/

section DesarguesLift

/-- Base coordinates $(0, 1, 2, 5, 6, 7)$ on `Fin 6` around which `prismDesarguesLift x` defines
an open $6$-dimensional family of strictly convex self-stressed triangular prisms projecting
directly onto `lineConfig x`. -/
noncomputable def prismRigidOrigin : Fin 6 → ℝ :=
  ![0, 1, 2, 5, 6, 7]

/-- Definitional unfolding of `prismRigidOrigin`. -/
theorem prismRigidOrigin_def : prismRigidOrigin = ![0, 1, 2, 5, 6, 7] := rfl

private lemma prismRigidOrigin_strictMono : StrictMono prismRigidOrigin := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k <;> simp [prismRigidOrigin] <;> norm_num

/-- `lineConfig prismRigidOrigin` satisfies `HasAlternatingPrismOrder`. -/
theorem hasAlternatingPrismOrder_prismRigidOrigin :
    HasAlternatingPrismOrder (lineConfig prismRigidOrigin) :=
  prismRigidOrigin_strictMono

/-- Explicit planar Desargues lift $\hat{p}(x) \colon \mathrm{Fin}\,6 \to \mathbb{R}^2$
determined by $x \colon \mathrm{Fin}\,6 \to \mathbb{R}$, with upper triangle $\{0, 2, 4\}$ at
heights $(0, 2, 0)$ and parallel rungs $\{0,1\}, \{2,3\}, \{4,5\}$ of slope $-3$, projecting onto
`lineConfig x` via `projCoord (le_succ 1)`. -/
def prismDesarguesLift (x : Fin 6 → ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[x 0, 0]
  | 1 => !₂[x 1, -3 * (x 1 - x 0)]
  | 2 => !₂[x 2, 2]
  | 3 => !₂[x 3, 2 - 3 * (x 3 - x 2)]
  | 4 => !₂[x 4, 0]
  | 5 => !₂[x 5, -3 * (x 5 - x 4)]

/-- Orthogonal projection of `prismDesarguesLift x` onto the $x$-axis equals `lineConfig x`. -/
theorem projCoord_comp_prismDesarguesLift (x : Fin 6 → ℝ) :
    projCoord (by decide : 1 ≤ 2) ∘ prismDesarguesLift x = lineConfig x := by
  ext i k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  fin_cases i <;> simp [projCoord_apply, prismDesarguesLift, lineConfig_apply]

/-- Cyclic convex boundary permutation `Fin 6 ≃ Fin 6` around `prismDesarguesLift x`:
$0 \to 1 \to 3 \to 5 \to 4 \to 2 \to 0$. -/
def prismConvexPerm : Equiv.Perm (Fin 6) where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 5
    | 4 => 4
    | 5 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | 3 => 2
    | 4 => 4
    | 5 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Closed-form equilibrium stress $\hat{\omega}(x)$ on `(triangularPrism, prismDesarguesLift x)`,
determined by the parallel-rung Desargues relation with slope $-3$. -/
noncomputable def prismDesarguesLiftStress (x : Fin 6 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  let d0 := x 1 - x 0
  let d1 := x 3 - x 2
  let d2 := x 5 - x 4
  let α : ℝ := -(3 / 2)
  let β : ℝ := (1 - α * (x 2 - x 0)) / (x 4 - x 0)
  let denom1 : ℝ := 1 - α * (d0 - d1) - β * (d0 - d2)
  let C1 : ℝ := -(α + β) / denom1
  let w01 : ℝ := -(α + β) / d0
  let w23 : ℝ := α / d1
  let w45 : ℝ := β / d2
  let w02 : ℝ := α * (α + β)
  let w04 : ℝ := β * (α + β)
  let w24 : ℝ := -(α * β)
  let w13 : ℝ := C1 * α
  let w15 : ℝ := C1 * β
  let w35 : ℝ := -(C1 * α * β) / (α + β)
  fun i j ↦ match i, j with
    | 0, 1 | 1, 0 => w01
    | 2, 3 | 3, 2 => w23
    | 4, 5 | 5, 4 => w45
    | 0, 2 | 2, 0 => w02
    | 0, 4 | 4, 0 => w04
    | 2, 4 | 4, 2 => w24
    | 1, 3 | 3, 1 => w13
    | 1, 5 | 5, 1 => w15
    | 3, 5 | 5, 3 => w35
    | _, _ => 0

private lemma prismRigid_ball_bounds {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    let d0 := x 1 - x 0
    let d1 := x 3 - x 2
    let d2 := x 5 - x 4
    let α : ℝ := -(3 / 2)
    let β : ℝ := (1 - α * (x 2 - x 0)) / (x 4 - x 0)
    let denom1 : ℝ := 1 - α * (d0 - d1) - β * (d0 - d2)
    (0 < d0 ∧ 98 / 100 < d0 ∧ d0 < 102 / 100) ∧
    (0 < d1 ∧ 298 / 100 < d1 ∧ d1 < 302 / 100) ∧
    (0 < d2 ∧ 98 / 100 < d2 ∧ d2 < 102 / 100) ∧
    (198 / 100 < x 2 - x 0 ∧ x 2 - x 0 < 202 / 100) ∧
    (598 / 100 < x 4 - x 0 ∧ x 4 - x 0 < 602 / 100) ∧
    (65 / 100 < β ∧ β < 68 / 100) ∧
    (-(85 / 100) < α + β ∧ α + β < -(82 / 100)) ∧
    (-(220 / 100) < denom1 ∧ denom1 < -(180 / 100)) := by
  have h0 := abs_lt.mp (hx 0)
  have h1 := abs_lt.mp (hx 1)
  have h2 := abs_lt.mp (hx 2)
  have h3 := abs_lt.mp (hx 3)
  have h4 := abs_lt.mp (hx 4)
  have h5 := abs_lt.mp (hx 5)
  have hb0 : prismRigidOrigin 0 = 0 := by simp [prismRigidOrigin]
  have hb1 : prismRigidOrigin 1 = 1 := by simp [prismRigidOrigin]
  have hb2 : prismRigidOrigin 2 = 2 := by simp [prismRigidOrigin]
  have hb3 : prismRigidOrigin 3 = 5 := by simp [prismRigidOrigin]
  have hb4 : prismRigidOrigin 4 = 6 := by simp [prismRigidOrigin]
  have hb5 : prismRigidOrigin 5 = 7 := by simp [prismRigidOrigin]
  rw [hb0] at h0; rw [hb1] at h1; rw [hb2] at h2
  rw [hb3] at h3; rw [hb4] at h4; rw [hb5] at h5
  have hd0 : 98 / 100 < x 1 - x 0 ∧ x 1 - x 0 < 102 / 100 := ⟨by linarith, by linarith⟩
  have hd1 : 298 / 100 < x 3 - x 2 ∧ x 3 - x 2 < 302 / 100 := ⟨by linarith, by linarith⟩
  have hd2 : 98 / 100 < x 5 - x 4 ∧ x 5 - x 4 < 102 / 100 := ⟨by linarith, by linarith⟩
  have hx20 : 198 / 100 < x 2 - x 0 ∧ x 2 - x 0 < 202 / 100 := ⟨by linarith, by linarith⟩
  have hx40 : 598 / 100 < x 4 - x 0 ∧ x 4 - x 0 < 602 / 100 := ⟨by linarith, by linarith⟩
  have hβ_lo : 65 / 100 < (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) := by
    rw [lt_div_iff₀ (by linarith [hx40.1])]; nlinarith only [hx20.1, hx40.2]
  have hβ_hi : (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) < 68 / 100 := by
    rw [div_lt_iff₀ (by linarith [hx40.1])]; nlinarith only [hx20.2, hx40.1]
  have hsum_lo : -(85 / 100 : ℝ) <
      -(3 / 2) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) := by linarith
  have hsum_hi : -(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) < -(82 / 100) := by
    linarith
  have hd01_lo : -(204 / 100 : ℝ) < (x 1 - x 0) - (x 3 - x 2) := by linarith [hd0.1, hd1.2]
  have hd01_hi : (x 1 - x 0) - (x 3 - x 2) < -(196 / 100) := by linarith [hd0.2, hd1.1]
  have hd02_lo : -(4 / 100 : ℝ) < (x 1 - x 0) - (x 5 - x 4) := by linarith [hd0.1, hd2.2]
  have hd02_hi : (x 1 - x 0) - (x 5 - x 4) < 4 / 100 := by linarith [hd0.2, hd2.1]
  have hden_lo : -(220 / 100 : ℝ) < 1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
      ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) * ((x 1 - x 0) - (x 5 - x 4)) := by
    nlinarith only [hd01_lo, hd02_lo, hd02_hi, hβ_lo, hβ_hi]
  have hden_hi : 1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
      ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) * ((x 1 - x 0) - (x 5 - x 4)) <
      -(180 / 100) := by
    nlinarith only [hd01_hi, hd02_lo, hd02_hi, hβ_lo, hβ_hi]
  exact ⟨⟨by linarith [hd0.1], hd0.1, hd0.2⟩, ⟨by linarith [hd1.1], hd1.1, hd1.2⟩,
    ⟨by linarith [hd2.1], hd2.1, hd2.2⟩, hx20, hx40, ⟨hβ_lo, hβ_hi⟩,
    ⟨hsum_lo, hsum_hi⟩, ⟨hden_lo, hden_hi⟩⟩

private lemma areaForm_sub_pos_of_ball {u1 v1 u2 v2 a1 b1 a2 b2 : ℝ}
    (ha : |(u1 - a1)| < 1 / 50) (hb : |(v1 - b1)| < 3 / 25)
    (hc : |(u2 - a2)| < 1 / 50) (hd : |(v2 - b2)| < 3 / 25)
    (ha_le : |a1| ≤ 7) (hb_le : |b1| ≤ 9) (hc_le : |a2| ≤ 7) (hd_le : |b2| ≤ 9)
    (hbase : 8 ≤ a1 * b2 - b1 * a2) :
    0 < u1 * v2 - v1 * u2 := by
  have hu1 : |u1 - a1| < 1 / 50 := ha
  have hv1 : |v1 - b1| < 3 / 25 := hb
  have hu2 : |u2 - a2| < 1 / 50 := hc
  have hv2 : |v2 - b2| < 3 / 25 := hd
  have hv2_bd : |v2| < 9 + 3 / 25 := by
    calc |v2| = |(v2 - b2) + b2| := by ring_nf
      _ ≤ |v2 - b2| + |b2| := abs_add_le _ _
      _ < 3 / 25 + 9 := by linarith
      _ = 9 + 3 / 25 := by ring
  have hu2_bd : |u2| < 7 + 1 / 50 := by
    calc |u2| = |(u2 - a2) + a2| := by ring_nf
      _ ≤ |u2 - a2| + |a2| := abs_add_le _ _
      _ < 1 / 50 + 7 := by linarith
      _ = 7 + 1 / 50 := by ring
  have herr1 : |u1 * v2 - a1 * b2| < 11 / 10 := by
    have hsplit : u1 * v2 - a1 * b2 = (u1 - a1) * v2 + a1 * (v2 - b2) := by ring
    rw [hsplit]
    have ht1 : |(u1 - a1) * v2| ≤ (1 / 50) * (9 + 3 / 25) := by
      rw [abs_mul]
      exact mul_le_mul hu1.le hv2_bd.le (abs_nonneg _) (by positivity)
    have ht2 : |a1 * (v2 - b2)| ≤ 7 * (3 / 25) := by
      rw [abs_mul]
      exact mul_le_mul ha_le hv2.le (abs_nonneg _) (by positivity)
    calc |(u1 - a1) * v2 + a1 * (v2 - b2)|
        ≤ |(u1 - a1) * v2| + |a1 * (v2 - b2)| := abs_add_le _ _
      _ ≤ (1 / 50) * (9 + 3 / 25) + 7 * (3 / 25) := add_le_add ht1 ht2
      _ < 11 / 10 := by norm_num
  have herr2 : |v1 * u2 - b1 * a2| < 11 / 10 := by
    have hsplit : v1 * u2 - b1 * a2 = (v1 - b1) * u2 + b1 * (u2 - a2) := by ring
    rw [hsplit]
    have ht1 : |(v1 - b1) * u2| ≤ (3 / 25) * (7 + 1 / 50) := by
      rw [abs_mul]
      exact mul_le_mul hv1.le hu2_bd.le (abs_nonneg _) (by positivity)
    have ht2 : |b1 * (u2 - a2)| ≤ 9 * (1 / 50) := by
      rw [abs_mul]
      exact mul_le_mul hb_le hu2.le (abs_nonneg _) (by positivity)
    calc |(v1 - b1) * u2 + b1 * (u2 - a2)|
        ≤ |(v1 - b1) * u2| + |b1 * (u2 - a2)| := abs_add_le _ _
      _ ≤ (3 / 25) * (7 + 1 / 50) + 9 * (1 / 50) := add_le_add ht1 ht2
      _ < 11 / 10 := by norm_num
  have h1 := (abs_lt.mp herr1).1
  have h2 := (abs_lt.mp herr2).2
  linarith

private lemma prismDesarguesLift_isStrictlyPosConvex {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    Polygon.IsStrictlyPosConvex stdPlaneOrientation
      ⟨fun k ↦ prismDesarguesLift x (prismConvexPerm k)⟩ := by
  have hx_diff : ∀ i j : Fin 6,
      |(prismDesarguesLift x i 0 - prismDesarguesLift x j 0) -
        (prismDesarguesLift prismRigidOrigin i 0 - prismDesarguesLift prismRigidOrigin j 0)| <
        1 / 50 := by
    intro i j
    have hi : |x i - prismRigidOrigin i| < 1 / 100 := hx i
    have hj : |x j - prismRigidOrigin j| < 1 / 100 := hx j
    have hi0 : prismDesarguesLift x i 0 = x i := by fin_cases i <;> rfl
    have hj0 : prismDesarguesLift x j 0 = x j := by fin_cases j <;> rfl
    have hbi0 : prismDesarguesLift prismRigidOrigin i 0 = prismRigidOrigin i := by
      fin_cases i <;> rfl
    have hbj0 : prismDesarguesLift prismRigidOrigin j 0 = prismRigidOrigin j := by
      fin_cases j <;> rfl
    rw [hi0, hj0, hbi0, hbj0]
    have hsplit : (x i - x j) - (prismRigidOrigin i - prismRigidOrigin j) =
        (x i - prismRigidOrigin i) - (x j - prismRigidOrigin j) := by ring
    rw [hsplit]
    linarith [abs_sub (x i - prismRigidOrigin i) (x j - prismRigidOrigin j)]
  have hy_err : ∀ i : Fin 6,
      |prismDesarguesLift x i 1 - prismDesarguesLift prismRigidOrigin i 1| < 3 / 50 := by
    intro i
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
    rcases (by fin_cases i <;> simp :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [prismDesarguesLift, Matrix.cons_val_one, sub_self, abs_zero]; norm_num
    · have hy : prismDesarguesLift x 1 1 - prismDesarguesLift prismRigidOrigin 1 1 =
          -3 * ((x 1 - prismRigidOrigin 1) - (x 0 - prismRigidOrigin 0)) := by
        simp [prismDesarguesLift]; ring
      rw [hy, abs_mul]
      have hsub := abs_sub (x 1 - prismRigidOrigin 1) (x 0 - prismRigidOrigin 0)
      norm_num at *; linarith
    · simp only [prismDesarguesLift, Matrix.cons_val_one, sub_self, abs_zero]; norm_num
    · have hy : prismDesarguesLift x 3 1 - prismDesarguesLift prismRigidOrigin 3 1 =
          -3 * ((x 3 - prismRigidOrigin 3) - (x 2 - prismRigidOrigin 2)) := by
        simp [prismDesarguesLift]; ring
      rw [hy, abs_mul]
      have hsub := abs_sub (x 3 - prismRigidOrigin 3) (x 2 - prismRigidOrigin 2)
      norm_num at *; linarith
    · simp only [prismDesarguesLift, Matrix.cons_val_one, sub_self, abs_zero]; norm_num
    · have hy : prismDesarguesLift x 5 1 - prismDesarguesLift prismRigidOrigin 5 1 =
          -3 * ((x 5 - prismRigidOrigin 5) - (x 4 - prismRigidOrigin 4)) := by
        simp [prismDesarguesLift]; ring
      rw [hy, abs_mul]
      have hsub := abs_sub (x 5 - prismRigidOrigin 5) (x 4 - prismRigidOrigin 4)
      norm_num at *; linarith
  have hy_diff : ∀ i j : Fin 6,
      |(prismDesarguesLift x i 1 - prismDesarguesLift x j 1) -
        (prismDesarguesLift prismRigidOrigin i 1 - prismDesarguesLift prismRigidOrigin j 1)| <
        3 / 25 := by
    intro i j
    have hsplit : (prismDesarguesLift x i 1 - prismDesarguesLift x j 1) -
        (prismDesarguesLift prismRigidOrigin i 1 - prismDesarguesLift prismRigidOrigin j 1) =
        (prismDesarguesLift x i 1 - prismDesarguesLift prismRigidOrigin i 1) -
        (prismDesarguesLift x j 1 - prismDesarguesLift prismRigidOrigin j 1) := by ring
    rw [hsplit]
    linarith [abs_sub (prismDesarguesLift x i 1 - prismDesarguesLift prismRigidOrigin i 1)
      (prismDesarguesLift x j 1 - prismDesarguesLift prismRigidOrigin j 1), hy_err i, hy_err j]
  refine ⟨by decide, fun i j hij hrot_ne ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff]
  change 0 < stdPlaneOrientation.areaForm
      (prismDesarguesLift x (prismConvexPerm (finRotate 6 i)) -
        prismDesarguesLift x (prismConvexPerm i))
      (prismDesarguesLift x (prismConvexPerm j) - prismDesarguesLift x (prismConvexPerm i))
  rw [stdPlaneOrientation_areaForm_apply]
  simp only [PiLp.sub_apply]
  refine areaForm_sub_pos_of_ball
    (hx_diff (prismConvexPerm (finRotate 6 i)) (prismConvexPerm i))
    (hy_diff (prismConvexPerm (finRotate 6 i)) (prismConvexPerm i))
    (hx_diff (prismConvexPerm j) (prismConvexPerm i))
    (hy_diff (prismConvexPerm j) (prismConvexPerm i)) ?_ ?_ ?_ ?_ ?_
  all_goals
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; apply hij; decide)
      | (exfalso; apply hrot_ne; decide)
      | (simp only [finRotate_apply, prismConvexPerm, prismDesarguesLift, prismRigidOrigin];
         norm_num)

/-- For every $x$ in the open `1 / 100`-ball around `prismRigidOrigin`, the six vertices of
`prismDesarguesLift x` are in strictly convex position. -/
theorem prismDesarguesLift_strictlyConvexPosition {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    ∀ v : Fin 6, prismDesarguesLift x v ∉
      convexHull ℝ (prismDesarguesLift x '' {w : Fin 6 | w ≠ v}) := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
    ⟨fun k ↦ prismDesarguesLift x (prismConvexPerm k)⟩
  have hpoly_conv : poly.IsStrictlyPosConvex stdPlaneOrientation :=
    prismDesarguesLift_isStrictlyPosConvex hx
  have hrange : ∀ v : Fin 6,
      prismDesarguesLift x '' {w : Fin 6 | w ≠ v} =
        (fun i ↦ poly i) '' {k : Fin 6 | k ≠ prismConvexPerm.symm v} := by
    intro v
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, poly]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨prismConvexPerm.symm w, fun h ↦ hw (by
        have := congrArg prismConvexPerm h
        simpa using this), by simp⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨prismConvexPerm k, fun h ↦ hk (by
        have := congrArg prismConvexPerm.symm h
        simpa using this), rfl⟩
  intro v hv
  rw [hrange v] at hv
  have hmem := strictlyConvexPosition_of_isStrictlyPosConvex hpoly_conv (prismConvexPerm.symm v)
  have hveq : prismDesarguesLift x v = poly (prismConvexPerm.symm v) := by
    simp [poly]
  exact hmem (hveq ▸ hv)

/-- Convex-hull boundary edges of `prismDesarguesLift x` for any $x$ in the `1 / 100`-ball around
`prismRigidOrigin` coincide with $\{0,1\}, \{1,3\}, \{3,5\}, \{5,4\}, \{4,2\}, \{2,0\}$. -/
theorem isConvexHullBoundaryEdge_prismDesarguesLift {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) (u v : Fin 6) :
    IsConvexHullBoundaryEdge (prismDesarguesLift x) u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 5) ∨
      (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨
      (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
    ⟨fun k ↦ prismDesarguesLift x (prismConvexPerm k)⟩
  have hpoly_conv : poly.IsStrictlyPosConvex stdPlaneOrientation :=
    prismDesarguesLift_isStrictlyPosConvex hx
  have hbdy := isConvexHullBoundaryEdge_iff_finRotate hpoly_conv
    (prismConvexPerm.symm u) (prismConvexPerm.symm v)
  have hcomp : IsConvexHullBoundaryEdge (fun i ↦ poly i)
        (prismConvexPerm.symm u) (prismConvexPerm.symm v) ↔
      IsConvexHullBoundaryEdge (prismDesarguesLift x) u v := by
    have hcomp' := isConvexHullBoundaryEdge_comp_equiv_iff prismConvexPerm
      (prismDesarguesLift x) (prismConvexPerm.symm u) (prismConvexPerm.symm v)
    simpa [poly, Function.comp_def] using hcomp'
  rw [← hcomp, hbdy]
  fin_cases u <;> fin_cases v <;> decide

private lemma prismDesarguesLift_bal_of_params
    {x0 x1 x2 x3 x4 x5 α β C1 : ℝ}
    (hd0 : x1 - x0 ≠ 0) (hd1 : x3 - x2 ≠ 0) (hd2 : x5 - x4 ≠ 0)
    (hsum : α + β ≠ 0) (hα : α = -(3 / 2 : ℝ))
    (hβ : β * (x4 - x0) = 1 - α * (x2 - x0))
    (hC1 : C1 * (1 - α * ((x1 - x0) - (x3 - x2)) - β * ((x1 - x0) - (x5 - x4))) = -(α + β)) :
    let d0 := x1 - x0
    let d1 := x3 - x2
    let d2 := x5 - x4
    let w01 := -(α + β) / d0
    let w23 := α / d1
    let w45 := β / d2
    let w02 := α * (α + β)
    let w04 := β * (α + β)
    let w24 := -(α * β)
    let w13 := C1 * α
    let w15 := C1 * β
    let w35 := -(C1 * α * β) / (α + β)
    (w01 * (x0 - x1) + w02 * (x0 - x2) + w04 * (x0 - x4) = 0 ∧
     w01 * (3 * d0) + w02 * (-2) = 0) ∧
    (w01 * (x1 - x0) + w13 * (x1 - x3) + w15 * (x1 - x5) = 0 ∧
     w01 * (-3 * d0) + w13 * (-3 * d0 - (2 - 3 * d1)) + w15 * (-3 * d0 + 3 * d2) = 0) ∧
    (w02 * (x2 - x0) + w23 * (x2 - x3) + w24 * (x2 - x4) = 0 ∧
     w02 * 2 + w23 * (3 * d1) + w24 * 2 = 0) ∧
    (w13 * (x3 - x1) + w23 * (x3 - x2) + w35 * (x3 - x5) = 0 ∧
     w13 * (2 - 3 * d1 + 3 * d0) + w23 * (-3 * d1) + w35 * (2 - 3 * d1 + 3 * d2) = 0) ∧
    (w04 * (x4 - x0) + w24 * (x4 - x2) + w45 * (x4 - x5) = 0 ∧
     w24 * (-2) + w45 * (3 * d2) = 0) ∧
    (w15 * (x5 - x1) + w35 * (x5 - x3) + w45 * (x5 - x4) = 0 ∧
     w15 * (-3 * d2 + 3 * d0) + w35 * (-3 * d2 - (2 - 3 * d1)) + w45 * (-3 * d2) = 0) := by
  dsimp only
  have hw01_pos : (-(α + β) / (x1 - x0)) * (x1 - x0) = -(α + β) := by field_simp [hd0]
  have hw01_neg : (-(α + β) / (x1 - x0)) * (x0 - x1) = α + β := by field_simp [hd0]; ring
  have hw23_pos : (α / (x3 - x2)) * (x3 - x2) = α := by field_simp [hd1]
  have hw23_neg : (α / (x3 - x2)) * (x2 - x3) = -α := by field_simp [hd1]; ring
  have hw45_pos : (β / (x5 - x4)) * (x5 - x4) = β := by field_simp [hd2]
  have hw45_neg : (β / (x5 - x4)) * (x4 - x5) = -β := by field_simp [hd2]; ring
  have hw01_y : (-(α + β) / (x1 - x0)) * (3 * (x1 - x0)) = 3 * -(α + β) := by field_simp [hd0]
  have hw23_y : (α / (x3 - x2)) * (3 * (x3 - x2)) = 3 * α := by field_simp [hd1]
  have hw45_y : (β / (x5 - x4)) * (3 * (x5 - x4)) = 3 * β := by field_simp [hd2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hw01_neg]; linear_combination -(α + β) * hβ
  · rw [hw01_y]; linear_combination -2 * (α + β) * hα
  · rw [hw01_pos]; linear_combination -C1 * hβ - hC1
  · have : (-(α + β) / (x1 - x0)) * (-3 * (x1 - x0)) = 3 * (α + β) := by field_simp [hd0]
    rw [this]
    linear_combination 3 * hC1 - 2 * C1 * hα
  · rw [hw23_neg]; linear_combination α * hβ
  · rw [hw23_y]; linear_combination 2 * α * hα
  · rw [hw23_pos]; field_simp [hsum]; linear_combination α * hC1 + C1 * α * hβ
  · have : (α / (x3 - x2)) * (-3 * (x3 - x2)) = -3 * α := by field_simp [hd1]
    rw [this]; field_simp [hsum]; linear_combination -3 * α * hC1 + 2 * C1 * α * hα
  · rw [hw45_neg]; linear_combination β * hβ
  · rw [hw45_y]; linear_combination 2 * β * hα
  · rw [hw45_pos]; field_simp [hsum]; linear_combination β * hC1 + C1 * β * hβ
  · have : (β / (x5 - x4)) * (-3 * (x5 - x4)) = -3 * β := by field_simp [hd2]
    rw [this]; field_simp [hsum]; linear_combination -3 * β * hC1 + 2 * C1 * β * hα

/-- `prismDesarguesLiftStress x` is an equilibrium stress for
`(triangularPrism, prismDesarguesLift x)` for every $x$ in the `1 / 100`-ball around
`prismRigidOrigin`. -/
theorem isEquilibriumStress_prismDesarguesLiftStress {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    IsEquilibriumStress triangularPrism (prismDesarguesLift x) (prismDesarguesLiftStress x) := by
  obtain ⟨⟨hd0_pos, _⟩, ⟨hd1_pos, _⟩, ⟨hd2_pos, _⟩, _, hx40, _, hsum_b, hden_b⟩ :=
    prismRigid_ball_bounds hx
  let α : ℝ := -(3 / 2)
  let β : ℝ := (1 - α * (x 2 - x 0)) / (x 4 - x 0)
  let denom1 : ℝ := 1 - α * ((x 1 - x 0) - (x 3 - x 2)) - β * ((x 1 - x 0) - (x 5 - x 4))
  let C1 : ℝ := -(α + β) / denom1
  have hx40_ne : x 4 - x 0 ≠ 0 := by linarith [hx40.1]
  have hd0_ne : x 1 - x 0 ≠ 0 := hd0_pos.ne'
  have hd1_ne : x 3 - x 2 ≠ 0 := hd1_pos.ne'
  have hd2_ne : x 5 - x 4 ≠ 0 := hd2_pos.ne'
  have hsum_ne : α + β ≠ 0 := by
    have h := hsum_b.2
    change -(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) < -(82 / 100) at h
    change -(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) ≠ 0
    linarith
  have hden_ne : denom1 ≠ 0 := by
    have h := hden_b.2
    change 1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
      ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) * ((x 1 - x 0) - (x 5 - x 4)) <
      -(180 / 100) at h
    change 1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
      ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) * ((x 1 - x 0) - (x 5 - x 4)) ≠ 0
    linarith
  have hβ_eq : β * (x 4 - x 0) = 1 - α * (x 2 - x 0) := by
    dsimp [β]; field_simp [hx40_ne]
  have hC1_eq : C1 * (1 - α * ((x 1 - x 0) - (x 3 - x 2)) -
      β * ((x 1 - x 0) - (x 5 - x 4))) = -(α + β) := by
    change (-(α + β) / denom1) * denom1 = -(α + β)
    field_simp [hden_ne]
  have hbal := prismDesarguesLift_bal_of_params hd0_ne hd1_ne hd2_ne hsum_ne rfl hβ_eq hC1_eq
  rcases hbal with ⟨⟨h0x, h0y⟩, ⟨h1x, h1y⟩, ⟨h2x, h2y⟩, ⟨h3x, h3y⟩, ⟨h4x, h4y⟩, ⟨h5x, h5y⟩⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j hnot
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hnot (by decide)).elim
  · intro i
    rcases (by fin_cases i <;> simp :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (x 0 - x 0) + (-(α + β) / (x 1 - x 0)) * (x 0 - x 1) +
          (α * (α + β)) * (x 0 - x 2) + 0 * (x 0 - x 3) + (β * (α + β)) * (x 0 - x 4) +
          0 * (x 0 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h0x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (0 - 0) + (-(α + β) / (x 1 - x 0)) * (0 - -3 * (x 1 - x 0)) +
          (α * (α + β)) * (0 - 2) + 0 * (0 - (2 - 3 * (x 3 - x 2))) +
          (β * (α + β)) * (0 - 0) + 0 * (0 - -3 * (x 5 - x 4)) = 0
        linear_combination h0y
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (-(α + β) / (x 1 - x 0)) * (x 1 - x 0) + 0 * (x 1 - x 1) + 0 * (x 1 - x 2) +
          (C1 * α) * (x 1 - x 3) + 0 * (x 1 - x 4) + (C1 * β) * (x 1 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h1x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (-(α + β) / (x 1 - x 0)) * (-3 * (x 1 - x 0) - 0) +
          0 * (-3 * (x 1 - x 0) - -3 * (x 1 - x 0)) + 0 * (-3 * (x 1 - x 0) - 2) +
          (C1 * α) * (-3 * (x 1 - x 0) - (2 - 3 * (x 3 - x 2))) +
          0 * (-3 * (x 1 - x 0) - 0) +
          (C1 * β) * (-3 * (x 1 - x 0) - -3 * (x 5 - x 4)) = 0
        linear_combination h1y
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (α * (α + β)) * (x 2 - x 0) + 0 * (x 2 - x 1) + 0 * (x 2 - x 2) +
          (α / (x 3 - x 2)) * (x 2 - x 3) + (-(α * β)) * (x 2 - x 4) + 0 * (x 2 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h2x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (α * (α + β)) * (2 - 0) + 0 * (2 - -3 * (x 1 - x 0)) + 0 * (2 - 2) +
          (α / (x 3 - x 2)) * (2 - (2 - 3 * (x 3 - x 2))) + (-(α * β)) * (2 - 0) +
          0 * (2 - -3 * (x 5 - x 4)) = 0
        simpa only [zero_mul, zero_add, add_zero, sub_zero, sub_sub_cancel] using h2y
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (x 3 - x 0) + (C1 * α) * (x 3 - x 1) + (α / (x 3 - x 2)) * (x 3 - x 2) +
          0 * (x 3 - x 3) + 0 * (x 3 - x 4) + (-(C1 * α * β) / (α + β)) * (x 3 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h3x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (2 - 3 * (x 3 - x 2) - 0) +
          (C1 * α) * (2 - 3 * (x 3 - x 2) - -3 * (x 1 - x 0)) +
          (α / (x 3 - x 2)) * (2 - 3 * (x 3 - x 2) - 2) +
          0 * (2 - 3 * (x 3 - x 2) - (2 - 3 * (x 3 - x 2))) +
          0 * (2 - 3 * (x 3 - x 2) - 0) +
          (-(C1 * α * β) / (α + β)) * (2 - 3 * (x 3 - x 2) - -3 * (x 5 - x 4)) = 0
        linear_combination h3y
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (β * (α + β)) * (x 4 - x 0) + 0 * (x 4 - x 1) + (-(α * β)) * (x 4 - x 2) +
          0 * (x 4 - x 3) + 0 * (x 4 - x 4) + (β / (x 5 - x 4)) * (x 4 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h4x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change (β * (α + β)) * (0 - 0) + 0 * (0 - -3 * (x 1 - x 0)) +
          (-(α * β)) * (0 - 2) + 0 * (0 - (2 - 3 * (x 3 - x 2))) + 0 * (0 - 0) +
          (β / (x 5 - x 4)) * (0 - -3 * (x 5 - x 4)) = 0
        linear_combination h4y
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (x 5 - x 0) + (C1 * β) * (x 5 - x 1) + 0 * (x 5 - x 2) +
          (-(C1 * α * β) / (α + β)) * (x 5 - x 3) + (β / (x 5 - x 4)) * (x 5 - x 4) +
          0 * (x 5 - x 5) = 0
        simpa only [zero_mul, zero_add, add_zero] using h5x
      · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.zero_apply, smul_eq_mul]
        change 0 * (-3 * (x 5 - x 4) - 0) +
          (C1 * β) * (-3 * (x 5 - x 4) - -3 * (x 1 - x 0)) + 0 * (-3 * (x 5 - x 4) - 2) +
          (-(C1 * α * β) / (α + β)) * (-3 * (x 5 - x 4) - (2 - 3 * (x 3 - x 2))) +
          (β / (x 5 - x 4)) * (-3 * (x 5 - x 4) - 0) +
          0 * (-3 * (x 5 - x 4) - -3 * (x 5 - x 4)) = 0
        linear_combination h5y

/-- For every $x$ in the `1 / 100`-ball around `prismRigidOrigin`, `(triangularPrism,
prismDesarguesLift x)` is super-stable and universally rigid in $\mathbb{R}^2$, with PSD stress
matrix `stressMatrix (prismDesarguesLiftStress x)` of rank $3$. -/
theorem isSuperStable_prismDesarguesLift_of_ball {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    (stressMatrix (prismDesarguesLiftStress x)).PosSemidef ∧
    (stressMatrix (prismDesarguesLiftStress x)).rank = 3 ∧
    IsSuperStable triangularPrism (prismDesarguesLift x) ∧
    IsUniversallyRigid triangularPrism (prismDesarguesLift x) := by
  obtain ⟨⟨hd0_pos, _⟩, ⟨hd1_pos, _⟩, ⟨hd2_pos, _⟩, _, _, hβ_b, hsum_b, hden_b⟩ :=
    prismRigid_ball_bounds hx
  have hβ_pos : 0 < (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) := by linarith [hβ_b.1]
  have hsum_neg : -(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) < 0 := by
    linarith [hsum_b.2]
  have hden_neg : 1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
      (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) * ((x 1 - x 0) - (x 5 - x 4)) < 0 := by
    linarith [hden_b.2]
  have hC1_neg : -(-(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) /
      (1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
        (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) * ((x 1 - x 0) - (x 5 - x 4))) < 0 :=
    div_neg_of_pos_of_neg (neg_pos.mpr hsum_neg) hden_neg
  have hw01_pos : 0 < prismDesarguesLiftStress x 0 1 := div_pos (neg_pos.mpr hsum_neg) hd0_pos
  have hw45_pos : 0 < prismDesarguesLiftStress x 4 5 := div_pos hβ_pos hd2_pos
  have hw02_pos : 0 < prismDesarguesLiftStress x 0 2 := mul_pos_of_neg_of_neg (by norm_num) hsum_neg
  have hw13_pos : 0 < prismDesarguesLiftStress x 1 3 := mul_pos_of_neg_of_neg hC1_neg (by norm_num)
  have hw24_pos : 0 < prismDesarguesLiftStress x 2 4 := by
    change 0 < -(-(3 / 2 : ℝ) * ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)))
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (by norm_num) hβ_pos)
  have hw35_pos : 0 < prismDesarguesLiftStress x 3 5 := by
    change 0 < -(-(-(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) /
      (1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
        (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) * ((x 1 - x 0) - (x 5 - x 4))) *
      -(3 / 2 : ℝ) * ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0))) /
      (-(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0))
    have hnum_neg : -(-(-(3 / 2 : ℝ) + (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0)) /
        (1 - -(3 / 2 : ℝ) * ((x 1 - x 0) - (x 3 - x 2)) -
          (1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0) * ((x 1 - x 0) - (x 5 - x 4))) *
        -(3 / 2 : ℝ) * ((1 - -(3 / 2 : ℝ) * (x 2 - x 0)) / (x 4 - x 0))) < 0 :=
      neg_lt_zero.mpr (mul_pos hw13_pos hβ_pos)
    exact div_pos_of_neg_of_neg hnum_neg hsum_neg
  have hw23_neg : prismDesarguesLiftStress x 2 3 ≤ 0 :=
    (div_neg_of_neg_of_pos (by norm_num) hd1_pos).le
  have hw04_neg : prismDesarguesLiftStress x 0 4 ≤ 0 :=
    (mul_neg_of_pos_of_neg hβ_pos hsum_neg).le
  have hw15_neg : prismDesarguesLiftStress x 1 5 ≤ 0 :=
    (mul_neg_of_neg_of_pos hC1_neg hβ_pos).le
  have hbdy : ∀ ⦃u v : Fin 6⦄,
      IsConvexHullBoundaryEdge (prismDesarguesLift x) u v →
        0 < prismDesarguesLiftStress x u v := by
    intro u v huv
    rw [isConvexHullBoundaryEdge_prismDesarguesLift hx] at huv
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; revert huv; decide)
      | exact hw01_pos
      | exact hw02_pos
      | exact hw13_pos
      | exact hw24_pos
      | exact hw35_pos
      | exact hw45_pos
  have hint : ∀ ⦃u v : Fin 6⦄, triangularPrism.Adj u v →
      ¬ IsConvexHullBoundaryEdge (prismDesarguesLift x) u v →
        prismDesarguesLiftStress x u v ≤ 0 := by
    intro u v hadj hnot
    rw [isConvexHullBoundaryEdge_prismDesarguesLift hx] at hnot
    fin_cases u <;> fin_cases v <;>
      first
      | (exfalso; revert hadj hnot; decide)
      | exact hw23_neg
      | exact hw04_neg
      | exact hw15_neg
  have heq := isEquilibriumStress_prismDesarguesLiftStress hx
  obtain ⟨hpsd, hrank⟩ := posSemidef_and_rank_stressMatrix_of_strictlyConvexPosition
    (by decide) triangularPrism (prismDesarguesLift_strictlyConvexPosition hx) heq hbdy hint
  have hspan := affineSpan_range_eq_top_of_strictlyConvexPosition
    (by decide : 3 ≤ Fintype.card (Fin 6)) (prismDesarguesLift_strictlyConvexPosition hx)
  have hdir : HasRigidEdgeDirections triangularPrism (prismDesarguesLift x) :=
    hasRigidEdgeDirections_of_strictlyConvexPosition (by decide) triangularPrism
      (prismDesarguesLift_strictlyConvexPosition hx) heq hbdy
  have hconic : ¬ OnConicAtInfinity triangularPrism (prismDesarguesLift x) :=
    (hasRigidEdgeDirections_iff_not_onConicAtInfinity hspan).mp hdir
  have hss : IsSuperStable triangularPrism (prismDesarguesLift x) :=
    ⟨prismDesarguesLiftStress x, heq, hpsd, by simpa [Fintype.card_fin] using hrank, hconic⟩
  exact ⟨hpsd, by simpa [Fintype.card_fin] using hrank, hss, hss.isUniversallyRigid⟩

end DesarguesLift

/-! ### Super-Stability and Universal Rigidity on the Line -/

section PrismLineSuperStability

private def prismTriangle024Emb : Fin 3 ↪ Fin 6 where
  toFun
    | 0 => 0
    | 1 => 2
    | 2 => 4
  inj' a b hab := by fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

private lemma prismTriangle024Emb_adj {a b : Fin 3} (hab : (⊤ : SimpleGraph (Fin 3)).Adj a b) :
    triangularPrism.Adj (prismTriangle024Emb a) (prismTriangle024Emb b) := by
  fin_cases a <;> fin_cases b <;>
    first | (exfalso; revert hab; decide) | (simp only [prismTriangle024Emb]; decide)

private lemma prismDesarguesLift_triangle024_affinelySpan {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    affineSpan ℝ (Set.range (prismDesarguesLift x ∘ prismTriangle024Emb)) = ⊤ := by
  obtain ⟨_, _, _, _, hx40, _, _, _⟩ := prismRigid_ball_bounds hx
  let pts := prismDesarguesLift x ∘ prismTriangle024Emb
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineBasis.mk pts
      (by
        rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
        intro c hc
        have hc1 : (c ⟨1, by decide⟩) • (prismDesarguesLift x 2 - prismDesarguesLift x 0) +
            (c ⟨2, by decide⟩) • (prismDesarguesLift x 4 - prismDesarguesLift x 0) = 0 := by
          have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
              {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
          have h12 : (∑ i : {x : Fin 3 // x ≠ 0}, c i • (pts i -ᵥ pts 0)) =
              c ⟨1, by decide⟩ • (prismDesarguesLift x 2 - prismDesarguesLift x 0) +
                c ⟨2, by decide⟩ • (prismDesarguesLift x 4 - prismDesarguesLift x 0) := by
            rw [hfin, Finset.sum_pair (by decide)]
            rfl
          rw [← h12]
          exact hc
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hc1
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hc1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply,
          prismDesarguesLift, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          PiLp.zero_apply] at h0 h1
        have hc1z : c ⟨1, by decide⟩ = 0 := by linarith
        have hc2z : c ⟨2, by decide⟩ = 0 := by
          rw [hc1z, zero_mul, zero_add, mul_eq_zero] at h0
          exact h0.resolve_right (by linarith [hx40.1])
        intro i
        rcases i with ⟨i, hi⟩
        fin_cases i
        · exact (hi rfl).elim
        · exact hc1z
        · exact hc2z)
      (by
        rw [eq_top_iff]
        intro z _
        let v1 : EuclideanSpace ℝ (Fin 2) := prismDesarguesLift x 2 - prismDesarguesLift x 0
        let v2 : EuclideanSpace ℝ (Fin 2) := prismDesarguesLift x 4 - prismDesarguesLift x 0
        let c1 : ℝ := z 1 / 2
        let c2 : ℝ := ((z 0 - x 0) - (z 1 / 2) * (x 2 - x 0)) / (x 4 - x 0)
        have hz_combo : z = (c1 • v1 + c2 • v2) +ᵥ prismDesarguesLift x 0 := by
          ext r
          fin_cases r <;> simp [v1, v2, prismDesarguesLift, c1, c2]
          field_simp [show x 4 - x 0 ≠ 0 by linarith [hx40.1]]
          ring
        rw [hz_combo]
        refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ ⟨0, rfl⟩)
        have hv1 : v1 ∈ (affineSpan ℝ (Set.range pts)).direction :=
          AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ ⟨1, rfl⟩) (subset_affineSpan ℝ _ ⟨0, rfl⟩)
        have hv2 : v2 ∈ (affineSpan ℝ (Set.range pts)).direction :=
          AffineSubspace.vsub_mem_direction
            (subset_affineSpan ℝ _ ⟨2, rfl⟩) (subset_affineSpan ℝ _ ⟨0, rfl⟩)
        exact Submodule.add_mem _ (Submodule.smul_mem _ c1 hv1)
          (Submodule.smul_mem _ c2 hv2))
  exact b.tot

/-- Every configuration `lineConfig x` with `x` in the open `1 / 100`-ball around
`prismRigidOrigin` satisfies `HasAlternatingPrismOrder` and `SameLineOrder _ (lineConfig
prismRigidOrigin)`, and is both **super-stable** and **universally rigid** on `triangularPrism`.
-/
theorem isSuperStable_prism_of_ball {x : Fin 6 → ℝ}
    (hx : ∀ i : Fin 6, |x i - prismRigidOrigin i| < 1 / 100) :
    HasAlternatingPrismOrder (lineConfig x) ∧
    SameLineOrder (lineConfig x) (lineConfig prismRigidOrigin) ∧
    IsSuperStable triangularPrism (lineConfig x) ∧
    IsUniversallyRigid triangularPrism (lineConfig x) := by
  have hx_step : ∀ k : Fin 5, x k.castSucc < x k.succ := fun k ↦ by
    have hk1 := abs_lt.mp (hx k.castSucc)
    have hk2 := abs_lt.mp (hx k.succ)
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl | rfl
    · change -(1 / 100) < x 0 - 0 ∧ x 0 - 0 < 1 / 100 at hk1
      change -(1 / 100) < x 1 - 1 ∧ x 1 - 1 < 1 / 100 at hk2
      change x 0 < x 1
      linarith
    · change -(1 / 100) < x 1 - 1 ∧ x 1 - 1 < 1 / 100 at hk1
      change -(1 / 100) < x 2 - 2 ∧ x 2 - 2 < 1 / 100 at hk2
      change x 1 < x 2
      linarith
    · change -(1 / 100) < x 2 - 2 ∧ x 2 - 2 < 1 / 100 at hk1
      change -(1 / 100) < x 3 - 5 ∧ x 3 - 5 < 1 / 100 at hk2
      change x 2 < x 3
      linarith
    · change -(1 / 100) < x 3 - 5 ∧ x 3 - 5 < 1 / 100 at hk1
      change -(1 / 100) < x 4 - 6 ∧ x 4 - 6 < 1 / 100 at hk2
      change x 3 < x 4
      linarith
    · change -(1 / 100) < x 4 - 6 ∧ x 4 - 6 < 1 / 100 at hk1
      change -(1 / 100) < x 5 - 7 ∧ x 5 - 7 < 1 / 100 at hk2
      change x 4 < x 5
      linarith
  have hx_mono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr hx_step
  have hord : HasAlternatingPrismOrder (lineConfig x) := hx_mono
  have hsame : SameLineOrder (lineConfig x) (lineConfig prismRigidOrigin) :=
    SameLineOrder.of_strictMono hord prismRigidOrigin_strictMono
  have h02 : x 0 < x 2 := hx_mono (by decide : (0 : Fin 6) < 2)
  have h24 : x 2 < x 4 := hx_mono (by decide : (2 : Fin 6) < 4)
  have h01 : x 0 < x 1 := hx_mono (by decide : (0 : Fin 6) < 1)
  obtain ⟨hhat_psd, hhat_rank, hhat_ss, _⟩ := isSuperStable_prismDesarguesLift_of_ball hx
  have hhat_span : affineSpan ℝ (Set.range (prismDesarguesLift x)) = ⊤ := hhat_ss.affineSpan_eq_top
  have hhat_eq : IsEquilibriumStress triangularPrism (prismDesarguesLift x)
      (prismDesarguesLiftStress x) := isEquilibriumStress_prismDesarguesLiftStress hx
  let p : Fin 6 → EuclideanSpace ℝ (Fin 1) := lineConfig x
  let ωtri : Fin 3 → Fin 3 → ℝ := flatTriangleStress (x 0) (x 2) (x 4)
  let ω₁ : Fin 6 → Fin 6 → ℝ := embedStress prismTriangle024Emb ωtri
  let ω : Fin 6 → Fin 6 → ℝ := prismDesarguesLiftStress x + ω₁
  have hp_eq_024 : (p ∘ prismTriangle024Emb) = lineConfig ![x 0, x 2, x 4] := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    fin_cases i <;> rfl
  have hωtri_eq : IsEquilibriumStress (⊤ : SimpleGraph (Fin 3))
      (p ∘ prismTriangle024Emb) ωtri := by
    rw [hp_eq_024]
    exact isEquilibriumStress_flatTriangleStress h02 h24
  have hω₁_eq : IsEquilibriumStress triangularPrism p ω₁ :=
    isEquilibriumStress_embedStress prismTriangle024Emb
      (fun _ _ hab ↦ prismTriangle024Emb_adj hab) hωtri_eq
  have hω_hat_eq : IsEquilibriumStress triangularPrism p (prismDesarguesLiftStress x) := by
    refine ⟨hhat_eq.1, fun i ↦ ?_⟩
    have hcomp := congrArg (projCoord (by decide : 1 ≤ 2)) (hhat_eq.2 i)
    rw [map_sum, map_zero] at hcomp
    have hproj : ∀ j : Fin 6,
        (projCoord (by decide : 1 ≤ 2))
            (prismDesarguesLiftStress x i j • (prismDesarguesLift x i - prismDesarguesLift x j)) =
          prismDesarguesLiftStress x i j • (p i - p j) := fun j ↦ by
      rw [map_smul, map_sub]
      have hpi : projCoord (by decide : 1 ≤ 2) (prismDesarguesLift x i) = p i :=
        congrFun (projCoord_comp_prismDesarguesLift x) i
      have hpj : projCoord (by decide : 1 ≤ 2) (prismDesarguesLift x j) = p j :=
        congrFun (projCoord_comp_prismDesarguesLift x) j
      rw [hpi, hpj]
    simpa [hproj] using hcomp
  have hω_eq : IsEquilibriumStress triangularPrism p ω :=
    (equilibriumStressSubmodule triangularPrism p).add_mem hω_hat_eq hω₁_eq
  have hω₁_psd : (stressMatrix ω₁).PosSemidef :=
    posSemidef_stressMatrix_embedStress prismTriangle024Emb
      (isFrameworkStress_flatTriangleStress _ _ _).symm
      (fun i ↦ (isFrameworkStress_flatTriangleStress _ _ _).diag_eq_zero i)
      (posSemidef_flatTriangleStress h02 h24)
  have hpsd : (stressMatrix ω).PosSemidef := posSemidef_stressMatrix_add hhat_psd hω₁_psd
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    affineSpan_range_lineConfig_eq_top ⟨0, 1, h01.ne⟩
  have hker_le : LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) ≤
      LinearMap.range (stressAffineEvalMap p) := by
    intro v hv
    have hv_mul : stressMatrix ω *ᵥ v = 0 := hv
    have hv_dot : v ⬝ᵥ (stressMatrix ω *ᵥ v) = 0 := by rw [hv_mul, dotProduct_zero]
    rw [stressMatrix_add, Matrix.add_mulVec, dotProduct_add] at hv_dot
    have h1 : 0 ≤ v ⬝ᵥ (stressMatrix (prismDesarguesLiftStress x) *ᵥ v) :=
      hhat_psd.dotProduct_mulVec_nonneg v
    have h2 : 0 ≤ v ⬝ᵥ (stressMatrix ω₁ *ᵥ v) := hω₁_psd.dotProduct_mulVec_nonneg v
    have hdot_hat : v ⬝ᵥ (stressMatrix (prismDesarguesLiftStress x) *ᵥ v) = 0 := by linarith
    have hdot_tri : v ⬝ᵥ (stressMatrix ω₁ *ᵥ v) = 0 := by linarith
    have hker_hat : stressMatrix (prismDesarguesLiftStress x) *ᵥ v = 0 :=
      (hhat_psd.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using hdot_hat)
    have hker_tri : stressMatrix ω₁ *ᵥ v = 0 :=
      (hω₁_psd.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using hdot_tri)
    let q : Fin 6 → EuclideanSpace ℝ (Fin 1) := lineConfig v
    have hq_hat : IsEquilibriumStress triangularPrism q (prismDesarguesLiftStress x) := by
      rw [hhat_eq.1.isEquilibriumStress_iff_dual_mulVec_eq_zero]
      intro ℓ
      let c : ℝ := ℓ (WithLp.toLp 2 ![1])
      have hcomp : ℓ ∘ q = c • v := funext fun i ↦ by
        have hqi : q i = (v i) • WithLp.toLp 2 ![1] := by
          ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [q, lineConfig_apply]
        rw [Function.comp_apply, hqi, map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hcomp, Matrix.mulVec_smul, hker_hat, smul_zero]
    have hq_tri : IsEquilibriumStress (⊤ : SimpleGraph (Fin 3))
        (q ∘ prismTriangle024Emb) ωtri := by
      rw [(isFrameworkStress_flatTriangleStress _ _ _).isEquilibriumStress_iff_dual_mulVec_eq_zero]
      intro ℓ
      let c : ℝ := ℓ (WithLp.toLp 2 ![1])
      have hmul_tri : stressMatrix ωtri *ᵥ (v ∘ prismTriangle024Emb) = 0 :=
        (stressMatrix_embedStress_mulVec_eq_zero_iff prismTriangle024Emb
          (fun i ↦ (isFrameworkStress_flatTriangleStress _ _ _).diag_eq_zero i) v).mp hker_tri
      have hcomp : ℓ ∘ (q ∘ prismTriangle024Emb) = c • (v ∘ prismTriangle024Emb) :=
          funext fun i ↦ by
        have hqi : q (prismTriangle024Emb i) =
            (v (prismTriangle024Emb i)) • WithLp.toLp 2 ![1] := by
          ext k; obtain rfl : k = 0 := Subsingleton.elim k 0; simp [q, lineConfig_apply]
        rw [Function.comp_apply, Function.comp_apply, hqi, map_smul, smul_eq_mul, Pi.smul_apply,
          smul_eq_mul]
        exact mul_comm (v (prismTriangle024Emb i)) c
      rw [hcomp, Matrix.mulVec_smul, hmul_tri, smul_zero]
    obtain ⟨A, hA⟩ := exists_affineMap_of_isEquilibriumStress_rank hhat_span hhat_eq
      (by rw [hhat_rank, Fintype.card_fin]) hq_hat
    have htri_span : affineSpan ℝ (Set.range (p ∘ prismTriangle024Emb)) = ⊤ := by
      rw [hp_eq_024]
      exact affineSpan_range_lineConfig_eq_top ⟨0, 1, h02.ne⟩
    obtain ⟨B, hB⟩ := exists_affineMap_of_isEquilibriumStress_rank htri_span hωtri_eq
      (by rw [rank_flatTriangleStress h02 h24, Fintype.card_fin]) hq_tri
    let C : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      B.comp (projCoord (by decide : 1 ≤ 2)).toAffineMap
    have hAC : ∀ i : Fin 3,
        A (prismDesarguesLift x (prismTriangle024Emb i)) =
          C (prismDesarguesLift x (prismTriangle024Emb i)) := fun i ↦ by
      have hp_tri : projCoord (by decide : 1 ≤ 2) (prismDesarguesLift x (prismTriangle024Emb i)) =
          p (prismTriangle024Emb i) := by
        simpa [p] using
          congrFun (projCoord_comp_prismDesarguesLift x) (prismTriangle024Emb i)
      have hBi : q (prismTriangle024Emb i) = B (p (prismTriangle024Emb i)) := hB i
      rw [← hA (prismTriangle024Emb i), hBi]
      change B (p (prismTriangle024Emb i)) = B (projCoord (by decide : 1 ≤ 2)
        (prismDesarguesLift x (prismTriangle024Emb i)))
      rw [hp_tri]
    have hAC_all : A = C := by
      refine AffineMap.ext_on (prismDesarguesLift_triangle024_affinelySpan hx) fun y hy ↦ ?_
      obtain ⟨i, rfl⟩ := hy
      exact hAC i
    let ℓ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ B.linear z 0
        map_add' := fun a b ↦ by simp [map_add]
        map_smul' := fun c a ↦ by simp [map_smul] }
    let c₀ : ℝ := B 0 0
    refine ⟨(ℓ, c₀), funext fun i ↦ ?_⟩
    rw [stressAffineEvalMap_apply]
    have hvi : v i = q i 0 := rfl
    have hp_i : projCoord (by decide : 1 ≤ 2) (prismDesarguesLift x i) = p i :=
      congrFun (projCoord_comp_prismDesarguesLift x) i
    have hqi : q i = B (p i) := by
      rw [hA i, hAC_all]
      change B (projCoord (by decide : 1 ≤ 2) (prismDesarguesLift x i)) = B (p i)
      rw [hp_i]
    rw [hvi, hqi]
    have hB_eq : B (p i) = B.linear (p i) + B 0 := by
      simpa [vadd_eq_add] using B.map_vadd 0 (p i)
    rw [hB_eq]
    rfl
  have hker_eq : LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
      LinearMap.range (stressAffineEvalMap p) :=
    le_antisymm hker_le (range_stressAffineEvalMap_le_ker_stressMatrix hω_eq)
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) =
      Fintype.card (Fin 6) := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  rw [hker_eq, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp_span,
    Fintype.card_fin] at hrn
  have hconic : ¬ OnConicAtInfinity triangularPrism p := by
    rintro ⟨Q, hQne, _, hadj⟩
    have hdot := hadj (by decide : triangularPrism.Adj 0 1)
    have hval : (p 0 - p 1).ofLp ⬝ᵥ (Q *ᵥ (p 0 - p 1).ofLp) =
        (x 0 - x 1) ^ 2 * Q 0 0 := by
      simp only [p, dotProduct, Matrix.mulVec, Fin.sum_univ_one, PiLp.sub_apply, lineConfig_apply]
      ring
    rw [hval, mul_eq_zero] at hdot
    have hQ00 : Q 0 0 = 0 := hdot.resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr h01.ne))
    apply hQne
    ext r s
    obtain rfl : r = 0 := Subsingleton.elim r 0
    obtain rfl : s = 0 := Subsingleton.elim s 0
    exact hQ00
  have hss : IsSuperStable triangularPrism p :=
    ⟨ω, hω_eq, hpsd, by rw [Fintype.card_fin]; omega, hconic⟩
  exact ⟨hord, hsame, hss, hss.isUniversallyRigid⟩

/-- Existence of a $\mathbb{Q}$-generic real-line realization of `triangularPrism` with
`HasAlternatingPrismOrder` (and matching `prismRigidOrigin`'s line order, which equals
`prismFlexOrigin`'s line order) that is super-stable and universally rigid. -/
theorem exists_isGenericConfig_isSuperStable_prism :
    ∃ p : Fin 6 → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧
      HasAlternatingPrismOrder p ∧
      SameLineOrder p (lineConfig prismRigidOrigin) ∧
      IsSuperStable triangularPrism p ∧
      IsUniversallyRigid triangularPrism p := by
  let p₀ := lineConfig prismRigidOrigin
  obtain ⟨p, hp_ball, hp_gen⟩ :=
    exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have hx : ∀ i : Fin 6, |p i 0 - prismRigidOrigin i| < 1 / 100 := fun i ↦ by
    have hi : dist (p i) (p₀ i) < 1 / 100 := (dist_pi_lt_iff (by norm_num)).mp hp_ball i
    rw [dist_eq_norm] at hi
    have hnorm : |p i 0 - prismRigidOrigin i| = ‖p i - p₀ i‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, lineConfig_apply, sq_abs]
    linarith
  have hp_eq : p = lineConfig (fun i ↦ p i 0) := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  obtain ⟨hord, hsame, hss, hur⟩ := isSuperStable_prism_of_ball hx
  rw [← hp_eq] at hord hsame hss hur
  exact ⟨p, hp_gen, hord, hsame, hss, hur⟩

end PrismLineSuperStability

/-! ### Infinite Chain Extension of the Universally Rigid Realization -/

section ChainSuperStability

private lemma stressMatrix_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → ι → ι → ℝ) :
    stressMatrix (∑ m ∈ s, f m) = ∑ m ∈ s, stressMatrix (f m) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext i j
    simp [stressMatrix_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stressMatrix_add, ih, Finset.sum_insert ha]

private lemma posSemidef_finset_sum {ι α : Type*}
    (s : Finset α) (M : α → Matrix ι ι ℝ) (hM : ∀ m ∈ s, (M m).PosSemidef) :
    (∑ m ∈ s, M m).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun m hm ↦ hM m (Finset.mem_insert_of_mem hm))

/-- Any chain-ordered line configuration `lineConfig x` on `prismChainGraph k` whose base prism
restriction `x ∘ Fin.castAdd k` lies in the open `1 / 100`-ball around `prismRigidOrigin` is
**super-stable** and **universally rigid**. -/
theorem isSuperStable_prismChainGraph_of_ball {k : ℕ} {x : Fin (6 + k) → ℝ}
    (hx_ball : ∀ i : Fin 6, |x (Fin.castAdd k i) - prismRigidOrigin i| < 1 / 100)
    (hx_mono : StrictMono x) :
    HasChainOrder (lineConfig x) ∧
    IsSuperStable (prismChainGraph k) (lineConfig x) ∧
    IsUniversallyRigid (prismChainGraph k) (lineConfig x) := by
  have hord : HasChainOrder (lineConfig x) := hx_mono
  obtain ⟨_, _, hss₀, _⟩ := isSuperStable_prism_of_ball hx_ball
  obtain ⟨ω₀, hω₀_eq, hω₀_psd, hω₀_rank, _⟩ := hss₀
  have hω₀_sym : ∀ i j : Fin 6, ω₀ i j = ω₀ j i := hω₀_eq.1.symm
  have hω₀_diag : ∀ i : Fin 6, ω₀ i i = 0 := hω₀_eq.1.diag_eq_zero
  let p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1) := lineConfig x
  let p₀ : Fin 6 → EuclideanSpace ℝ (Fin 1) := lineConfig (fun i : Fin 6 ↦ x (Fin.castAdd k i))
  let ωBase : Fin (6 + k) → Fin (6 + k) → ℝ :=
    embedStress (prismChainEmbed k).toEmbedding ω₀
  let ωTri : Fin k → Fin (6 + k) → Fin (6 + k) → ℝ := fun m ↦
    let a : Fin (6 + k) := ⟨4 + m.val, by omega⟩
    let b : Fin (6 + k) := ⟨5 + m.val, by omega⟩
    let c : Fin (6 + k) := ⟨6 + m.val, by omega⟩
    embedStress (prismChainTriangleEmb m.isLt) (flatTriangleStress (x a) (x b) (x c))
  let ω : Fin (6 + k) → Fin (6 + k) → ℝ := ωBase + ∑ m : Fin k, ωTri m
  have hp_base : (p ∘ ⇑(prismChainEmbed k)) = p₀ := rfl
  have hωBase_eq : IsEquilibriumStress (prismChainGraph k) p ωBase :=
    isEquilibriumStress_embedStress_embedding (prismChainEmbed k) (by
      rw [hp_base]
      exact hω₀_eq)
  have hωTri_eq : ∀ m : Fin k, IsEquilibriumStress (prismChainGraph k) p (ωTri m) := fun m ↦ by
    let a : Fin (6 + k) := ⟨4 + m.val, by omega⟩
    let b : Fin (6 + k) := ⟨5 + m.val, by omega⟩
    let c : Fin (6 + k) := ⟨6 + m.val, by omega⟩
    have hab : x a < x b := hx_mono (by simp [Fin.lt_def, a, b])
    have hbc : x b < x c := hx_mono (by simp [Fin.lt_def, b, c])
    have hp_tri : (p ∘ prismChainTriangleEmb m.isLt) = lineConfig ![x a, x b, x c] := by
      ext i r
      obtain rfl : r = 0 := Subsingleton.elim r 0
      fin_cases i <;> rfl
    refine isEquilibriumStress_embedStress (prismChainTriangleEmb m.isLt)
      (fun _ _ hij ↦ prismChainGraph_adj_triangle m.isLt hij) ?_
    rw [hp_tri]
    exact isEquilibriumStress_flatTriangleStress hab hbc
  have hωTri_sum_eq : IsEquilibriumStress (prismChainGraph k) p (∑ m : Fin k, ωTri m) := by
    refine Finset.sum_induction ωTri
      (fun f ↦ IsEquilibriumStress (prismChainGraph k) p f)
      (fun {f g} hf hg ↦ (equilibriumStressSubmodule (prismChainGraph k) p).add_mem hf hg)
      (isEquilibriumStress_zero (prismChainGraph k) p) (fun m _ ↦ hωTri_eq m)
  have hω_eq : IsEquilibriumStress (prismChainGraph k) p ω :=
    (equilibriumStressSubmodule (prismChainGraph k) p).add_mem hωBase_eq hωTri_sum_eq
  have hωBase_psd : (stressMatrix ωBase).PosSemidef :=
    posSemidef_stressMatrix_embedStress (prismChainEmbed k).toEmbedding hω₀_sym hω₀_diag hω₀_psd
  have hωTri_psd : ∀ m : Fin k, (stressMatrix (ωTri m)).PosSemidef := fun m ↦ by
    let a : Fin (6 + k) := ⟨4 + m.val, by omega⟩
    let b : Fin (6 + k) := ⟨5 + m.val, by omega⟩
    let c : Fin (6 + k) := ⟨6 + m.val, by omega⟩
    have hab : x a < x b := hx_mono (by simp [Fin.lt_def, a, b])
    have hbc : x b < x c := hx_mono (by simp [Fin.lt_def, b, c])
    exact posSemidef_stressMatrix_embedStress (prismChainTriangleEmb m.isLt)
      (isFrameworkStress_flatTriangleStress _ _ _).symm
      (fun i ↦ (isFrameworkStress_flatTriangleStress _ _ _).diag_eq_zero i)
      (posSemidef_flatTriangleStress hab hbc)
  have hstress_sum : stressMatrix (∑ m : Fin k, ωTri m) =
      ∑ m : Fin k, stressMatrix (ωTri m) :=
    stressMatrix_finset_sum Finset.univ ωTri
  have hωTri_sum_psd : (stressMatrix (∑ m : Fin k, ωTri m)).PosSemidef := by
    rw [hstress_sum]
    exact posSemidef_finset_sum Finset.univ (fun m ↦ stressMatrix (ωTri m)) fun m _ ↦ hωTri_psd m
  have hpsd : (stressMatrix ω).PosSemidef :=
    posSemidef_stressMatrix_add hωBase_psd hωTri_sum_psd
  have hx01 : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ := hx_mono (by simp [Fin.lt_def])
  have hx01_base : x (Fin.castAdd k 0) < x (Fin.castAdd k 1) := hx01
  have hp_span : affineSpan ℝ (Set.range p) = ⊤ :=
    affineSpan_range_lineConfig_eq_top ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hx01.ne⟩
  have hp₀_span : affineSpan ℝ (Set.range p₀) = ⊤ :=
    affineSpan_range_lineConfig_eq_top ⟨0, 1, hx01_base.ne⟩
  have hker_le : LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) ≤
      LinearMap.range (stressAffineEvalMap p) := by
    intro v hv
    have hv_mul : stressMatrix ω *ᵥ v = 0 := hv
    have hv_dot : v ⬝ᵥ (stressMatrix ω *ᵥ v) = 0 := by rw [hv_mul, dotProduct_zero]
    rw [stressMatrix_add, Matrix.add_mulVec, dotProduct_add] at hv_dot
    have h1 : 0 ≤ v ⬝ᵥ (stressMatrix ωBase *ᵥ v) := hωBase_psd.dotProduct_mulVec_nonneg v
    have h2 : 0 ≤ v ⬝ᵥ (stressMatrix (∑ m : Fin k, ωTri m) *ᵥ v) :=
      hωTri_sum_psd.dotProduct_mulVec_nonneg v
    have hdot_base : v ⬝ᵥ (stressMatrix ωBase *ᵥ v) = 0 := by linarith
    have hdot_sum : v ⬝ᵥ (stressMatrix (∑ m : Fin k, ωTri m) *ᵥ v) = 0 := by linarith
    have hker_base : stressMatrix ωBase *ᵥ v = 0 :=
      (hωBase_psd.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using hdot_base)
    have hmul_base : stressMatrix ω₀ *ᵥ (v ∘ (prismChainEmbed k).toEmbedding) = 0 :=
      (stressMatrix_embedStress_mulVec_eq_zero_iff (prismChainEmbed k).toEmbedding hω₀_diag v).mp
        hker_base
    have hmem_base : (v ∘ (prismChainEmbed k).toEmbedding) ∈
        LinearMap.ker (Matrix.mulVecLin (stressMatrix ω₀)) := hmul_base
    rw [ker_stressMatrix_eq_range_stressAffineEvalMap hp₀_span hω₀_eq
      (by rw [Fintype.card_fin] at hω₀_rank ⊢; omega)] at hmem_base
    obtain ⟨⟨ℓ, c₀⟩, hℓc⟩ := hmem_base
    have hv_base : ∀ i : Fin 6, v (Fin.castAdd k i) = ℓ (p₀ i) + c₀ := fun i ↦ by
      have hi := congr_fun hℓc i
      rw [stressAffineEvalMap_apply] at hi
      exact hi.symm
    have hdot_tri : ∀ m : Fin k, v ⬝ᵥ (stressMatrix (ωTri m) *ᵥ v) = 0 := fun m ↦ by
      rw [hstress_sum, Matrix.sum_mulVec] at hdot_sum
      simp only [dotProduct_sum] at hdot_sum
      have hge0 : ∀ m' ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ v ⬝ᵥ (stressMatrix (ωTri m') *ᵥ v) := fun m' _ ↦
        (hωTri_psd m').dotProduct_mulVec_nonneg v
      exact (Finset.sum_eq_zero_iff_of_nonneg hge0).mp hdot_sum m (Finset.mem_univ m)
    have hker_tri : ∀ m : Fin k, stressMatrix (ωTri m) *ᵥ v = 0 := fun m ↦
      ((hωTri_psd m).dotProduct_mulVec_zero_iff (x := v)).mp (by simpa using hdot_tri m)
    have hv_nat : ∀ n : ℕ, (hn : n < 6 + k) → v ⟨n, hn⟩ = ℓ (p ⟨n, hn⟩) + c₀ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        by_cases hn6 : n < 6
        · have hfin : (⟨n, hn⟩ : Fin (6 + k)) = Fin.castAdd k ⟨n, hn6⟩ := Fin.ext rfl
          rw [hfin]
          exact hv_base ⟨n, hn6⟩
        · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = 6 + m := ⟨n - 6, by omega⟩
          have hm_lt : m < k := by omega
          let mFin : Fin k := ⟨m, hm_lt⟩
          let a : Fin (6 + k) := ⟨4 + m, by omega⟩
          let b : Fin (6 + k) := ⟨5 + m, by omega⟩
          let c : Fin (6 + k) := ⟨6 + m, by omega⟩
          have hc_eq : (⟨n, hn⟩ : Fin (6 + k)) = c := Fin.ext hm_eq
          have ha_lt : 4 + m < n := by omega
          have hb_lt : 5 + m < n := by omega
          have ha_eq : v a = ℓ (p a) + c₀ := ih (4 + m) ha_lt (by omega)
          have hb_eq : v b = ℓ (p b) + c₀ := ih (5 + m) hb_lt (by omega)
          have hab : x a < x b := hx_mono (by simp [Fin.lt_def, a, b])
          have hbc : x b < x c := hx_mono (by simp [Fin.lt_def, b, c])
          let ωm := flatTriangleStress (x a) (x b) (x c)
          have hmul_m : stressMatrix ωm *ᵥ (v ∘ prismChainTriangleEmb hm_lt) = 0 :=
            (stressMatrix_embedStress_mulVec_eq_zero_iff (prismChainTriangleEmb hm_lt)
              (fun i ↦ (isFrameworkStress_flatTriangleStress _ _ _).diag_eq_zero i) v).mp
              (hker_tri mFin)
          have hp_tri : (p ∘ prismChainTriangleEmb hm_lt) = lineConfig ![x a, x b, x c] := by
            ext i r
            obtain rfl : r = 0 := Subsingleton.elim r 0
            fin_cases i <;> rfl
          have htri_span : affineSpan ℝ (Set.range (lineConfig ![x a, x b, x c])) = ⊤ :=
            affineSpan_range_lineConfig_eq_top ⟨0, 1, hab.ne⟩
          have hker_m : (v ∘ prismChainTriangleEmb hm_lt) ∈
              LinearMap.range (stressAffineEvalMap (lineConfig ![x a, x b, x c])) := by
            rw [← ker_stressMatrix_eq_range_stressAffineEvalMap htri_span
              (isEquilibriumStress_flatTriangleStress hab hbc)
              (by rw [rank_flatTriangleStress hab hbc, Fintype.card_fin])]
            exact hmul_m
          obtain ⟨⟨ℓ', c'⟩, hℓ'c'⟩ := hker_m
          have h0_eq : ℓ' (lineConfig ![x a, x b, x c] 0) + c' = ℓ (p a) + c₀ := by
            have h := congr_fun hℓ'c' 0
            have hv0 : (v ∘ prismChainTriangleEmb hm_lt) 0 = v a := rfl
            rw [stressAffineEvalMap_apply, hv0] at h
            exact h.trans ha_eq
          have h1_eq : ℓ' (lineConfig ![x a, x b, x c] 1) + c' = ℓ (p b) + c₀ := by
            have h := congr_fun hℓ'c' 1
            have hv1 : (v ∘ prismChainTriangleEmb hm_lt) 1 = v b := rfl
            rw [stressAffineEvalMap_apply, hv1] at h
            exact h.trans hb_eq
          have h2_eq : ℓ' (lineConfig ![x a, x b, x c] 2) + c' = v c := by
            have h := congr_fun hℓ'c' 2
            have hv2 : (v ∘ prismChainTriangleEmb hm_lt) 2 = v c := rfl
            rw [stressAffineEvalMap_apply, hv2] at h
            exact h
          let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
          have hpa_e1 : p a = (x a) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [p, lineConfig_apply, e₁]
          have hpb_e1 : p b = (x b) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [p, lineConfig_apply, e₁]
          have hpc_e1 : p c = (x c) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [p, lineConfig_apply, e₁]
          have hta_e1 : lineConfig ![x a, x b, x c] 0 = (x a) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [lineConfig_apply, e₁]
          have htb_e1 : lineConfig ![x a, x b, x c] 1 = (x b) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [lineConfig_apply, e₁]
          have htc_e1 : lineConfig ![x a, x b, x c] 2 = (x c) • e₁ := by
            ext r; obtain rfl : r = 0 := Subsingleton.elim r 0; simp [lineConfig_apply, e₁]
          rw [hta_e1, map_smul, smul_eq_mul, hpa_e1, map_smul, smul_eq_mul] at h0_eq
          rw [htb_e1, map_smul, smul_eq_mul, hpb_e1, map_smul, smul_eq_mul] at h1_eq
          rw [htc_e1, map_smul, smul_eq_mul] at h2_eq
          have hslope : ℓ' e₁ = ℓ e₁ := by
            have hsub : (x b - x a) * ℓ' e₁ = (x b - x a) * ℓ e₁ := by linarith
            exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') hsub
          have hc' : c' = c₀ := by rw [hslope] at h0_eq; linarith
          have hvc_fin : v c = ℓ (p c) + c₀ := by
            rw [← h2_eq, hslope, hc', hpc_e1, map_smul, smul_eq_mul]
          rw [hc_eq]
          exact hvc_fin
    refine ⟨(ℓ, c₀), funext fun u ↦ ?_⟩
    rw [stressAffineEvalMap_apply]
    simpa using (hv_nat u.val u.isLt).symm
  have hker_eq : LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
      LinearMap.range (stressAffineEvalMap p) :=
    le_antisymm hker_le (range_stressAffineEvalMap_le_ker_stressMatrix hω_eq)
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) =
      Fintype.card (Fin (6 + k)) := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  rw [hker_eq, finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp_span,
    Fintype.card_fin] at hrn
  have hconic : ¬ OnConicAtInfinity (prismChainGraph k) p := by
    rintro ⟨Q, hQne, _, hadj⟩
    have h01_adj : (prismChainGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [prismChainGraph_adj_iff]
      have h01_tri : triangularPrism.Adj 0 1 := by decide
      exact Or.inl ⟨by simp, by simp, h01_tri⟩
    have hdot := hadj h01_adj
    have hval : (p ⟨0, by omega⟩ - p ⟨1, by omega⟩).ofLp ⬝ᵥ
        (Q *ᵥ (p ⟨0, by omega⟩ - p ⟨1, by omega⟩).ofLp) =
        (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 * Q 0 0 := by
      simp only [p, dotProduct, Matrix.mulVec, Fin.sum_univ_one, PiLp.sub_apply, lineConfig_apply]
      ring
    rw [hval, mul_eq_zero] at hdot
    have hQ00 : Q 0 0 = 0 := hdot.resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hx01.ne))
    apply hQne
    ext r s
    obtain rfl : r = 0 := Subsingleton.elim r 0
    obtain rfl : s = 0 := Subsingleton.elim s 0
    exact hQ00
  have hss : IsSuperStable (prismChainGraph k) p :=
    ⟨ω, hω_eq, hpsd, by rw [Fintype.card_fin]; omega, hconic⟩
  exact ⟨hord, hss, hss.isUniversallyRigid⟩

/-- For every $k \in \mathbb{N}$, there exists a $\mathbb{Q}$-generic configuration
`p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)` satisfying `HasChainOrder p` such that
`(prismChainGraph k, p)` is super-stable and universally rigid. -/
theorem exists_isGenericConfig_isSuperStable_prismChainGraph (k : ℕ) :
    ∃ p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧
      HasChainOrder p ∧
      IsSuperStable (prismChainGraph k) p ∧
      IsUniversallyRigid (prismChainGraph k) p := by
  let x₀ : Fin (6 + k) → ℝ := fun u ↦
    if hu : u.val < 6 then prismRigidOrigin ⟨u.val, hu⟩ else (u.val : ℝ) + 2
  let p₀ := lineConfig x₀
  obtain ⟨p, hp_ball, hp_gen⟩ :=
    exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 100)
  have hdist : ∀ u : Fin (6 + k), |p u 0 - x₀ u| < 1 / 100 := fun u ↦ by
    have hu : dist (p u) (p₀ u) < 1 / 100 := (dist_pi_lt_iff (by norm_num)).mp hp_ball u
    rw [dist_eq_norm] at hu
    have hnorm : |p u 0 - x₀ u| = ‖p u - p₀ u‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, lineConfig_apply, sq_abs]
    linarith
  have hx_ball : ∀ i : Fin 6, |p (Fin.castAdd k i) 0 - prismRigidOrigin i| < 1 / 100 := fun i ↦ by
    have hxi : x₀ (Fin.castAdd k i) = prismRigidOrigin i := by
      simp [x₀, i.isLt]
    simpa [hxi] using hdist (Fin.castAdd k i)
  have hx_step : ∀ m : ℕ, (hm : m + 1 < 6 + k) →
      p ⟨m, by omega⟩ 0 < p ⟨m + 1, hm⟩ 0 := fun m hm ↦ by
    have hgap : (9 / 10 : ℝ) ≤ x₀ ⟨m + 1, hm⟩ - x₀ ⟨m, by omega⟩ := by
      by_cases hm5 : m + 1 < 6
      · simp only [x₀, hm5, ↓reduceDIte, show m < 6 by omega]
        have hm_lt5 : m < 5 := by omega
        interval_cases m <;> simp [prismRigidOrigin] <;> norm_num
      · by_cases hm0 : m < 6
        · have hm_eq : m = 5 := by omega
          subst hm_eq
          simp only [x₀, show (5 : ℕ) < 6 by omega, show ¬ ((5 + 1 : ℕ) < 6) by omega,
            ↓reduceDIte, prismRigidOrigin]
          norm_num
        · simp only [x₀, hm5, hm0, ↓reduceDIte]
          push_cast
          norm_num
    have hdm := abs_lt.mp (hdist ⟨m, by omega⟩)
    have hdm1 := abs_lt.mp (hdist ⟨m + 1, hm⟩)
    linarith
  have hmono : HasChainOrder p := by
    rw [hasChainOrder_iff]
    intro a b hab
    have hdiff : ∀ d : ℕ, ∀ i j : Fin (6 + k), j.val = i.val + (d + 1) → p i 0 < p j 0 := by
      intro d
      induction d with
      | zero =>
        intro i j hij
        have hij' : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij
        rw [hij']
        exact hx_step i.val (by omega)
      | succ d ih =>
        intro i j hij
        let mid : Fin (6 + k) := ⟨i.val + (d + 1), by omega⟩
        have h1 : p i 0 < p mid 0 := ih i mid rfl
        have hmid : mid.val = i.val + (d + 1) := rfl
        have h2 : p mid 0 < p j 0 := by
          have hj' : j = ⟨mid.val + 1, by omega⟩ := Fin.ext (by omega)
          rw [hj']
          exact hx_step mid.val (by omega)
        exact lt_trans h1 h2
    exact hdiff (b.val - a.val - 1) a b (by change a.val < b.val at hab; omega)
  have hp_eq : p = lineConfig (fun u ↦ p u 0) := by
    ext u r
    obtain rfl : r = 0 := Subsingleton.elim r 0
    rfl
  obtain ⟨_, hss, hur⟩ := isSuperStable_prismChainGraph_of_ball hx_ball hmono
  rw [← hp_eq] at hss hur
  exact ⟨p, hp_gen, hmono, hss, hur⟩

end ChainSuperStability

end Papers.arxiv_2104_01892
