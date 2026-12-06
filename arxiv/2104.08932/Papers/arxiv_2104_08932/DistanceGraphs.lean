module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Nam Le, Tung Tho Nguyen, "Integer
   solutions of $a^2+ab+b^2=7^n$", arXiv:2104.08932, https://arxiv.org/abs/2104.08932. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Geometry.Euclidean.RationalDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Geometry.Euclidean.Sphere.Ptolemy

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Integral and Odd Distance Graph Embeddings

This module formalizes the geometric graph constructions in Le and Nguyen (`arXiv:2104.08932`):
1. The integral and odd distance graphs on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), reusing
   the canonical `SimpleGraph.wheelGraph` and `EuclideanGeometry.IsIntegralDistanceSet`.
2. The six-point cyclic configuration $A_1, A_2, A_3, B_1, B_2, B_3$ on the circle of radius
   $7/\sqrt{3}$, its pairwise distances $\{3, 5, 7, 8\}$, Ptolemy's identity on $A_1 A_2 B_2 A_3$,
   the induced embedding $K_{2,2,2} \hookrightarrow \mathrm{OddDist}(\mathbb{R}^2)$, the induced
   $K_6$ in `integralDistanceGraph`, the odd $5$-cycle $A_1 B_1 A_2 A_3 B_3$, and the integral
   $5$-wheel $W_5$.
3. The nine-point cyclic configuration $A_1, A_2, A_3, B_1, B_2, B_3, C_1, C_2, C_3$ on the circle
   of radius $49/\sqrt{3}$, its pairwise distances $\{16, 21, 35, 39, 49, 55, 56\}$, Ptolemy's
   identities on $A_1 C_3 B_3 A_3$ and $C_3 A_1 B_2 A_3$, the induced embedding
   $K_{3,3,3} \hookrightarrow \mathrm{OddDist}(\mathbb{R}^2)$, the induced complete graph $K_9$ in
   the integral distance graph, and the deduced $5$-wheel $W_5$ and $7$-wheel $W_7$ embeddings.

## Main declarations

* `integralDistanceGraph`, `oddDistanceGraph`, `oddDistanceGraph_le_integralDistanceGraph`,
  `planePt`
* `fig1Point`, `fig1_on_circle`, `fig1_cospherical`, `fig1_dist_A`, `fig1_dist_B`,
  `fig1_dist_AB_three`, `fig1_dist_AB_five`, `fig1_dist_AB_eight`, `fig1_ptolemy_B2_A1`
* `fig1_odd_K222`, `fig1_integral_K6`, `fig1_isIntegralDistanceSet`, `fig1_integral_fiveWheel`,
  `fig1_integral_fiveWheel_injective`, `fig1_fiveCycle_odd`, `fig1_fiveCycle_odd_injective`,
  `fig1_fiveCycle_not_induced`, `fig1_B2_odd_to_four_cycle_verts`
* `fig2Point`, `fig2_on_circle`, `fig2_cospherical`, `fig2_dist_A`, `fig2_dist_B`, `fig2_dist_C`,
  `fig2_dist_AB_twentyOne`, `fig2_dist_AB_thirtyFive`, `fig2_dist_AB_fiftySix`,
  `fig2_dist_AC_sixteen`, `fig2_dist_AC_thirtyNine`, `fig2_dist_AC_fiftyFive`,
  `fig2_dist_BC_twentyOne`, `fig2_dist_BC_thirtyFive`, `fig2_dist_BC_eq_56`,
  `fig2_ptolemy_B3_C3`, `fig2_caption_discrepancy`
* `fig2_odd_K333`, `fig2_integral_K9`, `fig2_isIntegralDistanceSet`, `fig2_integral_fiveWheel`,
  `fig2_integral_fiveWheel_injective`, `fig2_integral_sevenWheel`,
  `fig2_integral_sevenWheel_injective`

## Source correspondence

* First cyclic construction (first ``, lines 225–278): `fig1Point`,
  `fig1_on_circle`, `fig1_cospherical`, `fig1_dist_*`, `fig1_ptolemy_B2_A1`, `fig1_odd_K222`,
  `fig1_integral_K6`, `fig1_isIntegralDistanceSet`, `fig1_integral_fiveWheel`,
  `fig1_fiveCycle_odd`, `fig1_B2_odd_to_four_cycle_verts`.
* Second cyclic construction (second ``, lines 280–327): `fig2Point`,
  `fig2_on_circle`, `fig2_cospherical`, `fig2_dist_*`, `fig2_ptolemy_B3_C3`,
  `fig2_caption_discrepancy`, `fig2_odd_K333`, `fig2_integral_K9`, `fig2_isIntegralDistanceSet`,
  `fig2_integral_fiveWheel`, `fig2_integral_sevenWheel`.

## Formalization Notes

* **Second construction caption distance discrepancy**: In the caption of the second figure of the
  paper, the segments $B_1 C_2$, $B_2 C_3$, and $C_1 B_3$ are stated to have length $55$. From the
  circumcircle of radius $49/\sqrt{3}$ with $A_1 C_3 = A_3 C_2 = A_2 C_1 = 16$ and
  $C_3 A_3 = A_2 C_2 = A_1 C_1 = 39$, Ptolemy's theorem on $C_3 A_1 B_2 A_3$ gives
  $16 \cdot 35 + 56 \cdot 39 = 56 \cdot 49$, so $|B_1 C_2| = |B_2 C_3| = |C_1 B_3| = 56$
  (whereas $|A_1 C_2| = |A_2 C_3| = |A_3 C_1| = 55$). Because $56$ is even, the three parts
  $\{A_1, B_2, C_3\}$, $\{A_2, B_3, C_1\}$, and $\{A_3, B_1, C_2\}$ remain independent sets in
  `oddDistanceGraph`, preserving the induced $K_{3,3,3}$ embedding `fig2_odd_K333`.
-/

public section

namespace Papers.arxiv_2104_08932

/-! ### Integral and Odd Distance Graphs -/

/-- The integral distance graph on $\mathbb{R}^2$, where distinct points are adjacent iff their
Euclidean distance is a natural number. -/
def integralDistanceGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := p ≠ q ∧ ∃ n : ℕ, dist p q = n
  symm := ⟨fun _ _ ⟨hne, n, hd⟩ => ⟨hne.symm, n, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `integralDistanceGraph`. -/
@[simp]
theorem integralDistanceGraph_adj (p q : EuclideanSpace ℝ (Fin 2)) :
    integralDistanceGraph.Adj p q ↔ p ≠ q ∧ ∃ n : ℕ, dist p q = n :=
  Iff.rfl

/-- The odd distance graph on $\mathbb{R}^2$, where points are adjacent iff their Euclidean
distance is an odd natural number. -/
def oddDistanceGraph : SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := ∃ k : ℕ, Odd k ∧ dist p q = k
  symm := ⟨fun _ _ ⟨k, hk, hd⟩ => ⟨k, hk, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun p ⟨k, hk, hd⟩ => by
    rw [dist_self] at hd
    exact absurd hd.symm (Nat.cast_ne_zero.mpr hk.pos.ne')⟩

/-- Adjacency characterization for `oddDistanceGraph`. -/
@[simp]
theorem oddDistanceGraph_adj (p q : EuclideanSpace ℝ (Fin 2)) :
    oddDistanceGraph.Adj p q ↔ ∃ k : ℕ, Odd k ∧ dist p q = k :=
  Iff.rfl

/-- Every edge of the odd distance graph is an edge of the integral distance graph. -/
theorem oddDistanceGraph_le_integralDistanceGraph :
    oddDistanceGraph ≤ integralDistanceGraph := by
  intro p q ⟨k, hk, hd⟩
  refine ⟨fun hpq => ?_, k, hd⟩
  subst hpq
  rw [dist_self] at hd
  exact absurd hd.symm (Nat.cast_ne_zero.mpr hk.pos.ne')

/-! ### Planar Coordinate Helpers -/

/-- Planar point $(x, y / \sqrt{3}) \in \mathbb{R}^2$, chosen so squared Euclidean distances
between points with rational coordinates are rational. -/
noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y / Real.sqrt 3]

private lemma planePt_norm_sq (x y : ℝ) : ‖planePt x y‖ ^ 2 = x ^ 2 + y ^ 2 / 3 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [planePt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma planePt_dist_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 / 3 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [planePt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sq_abs]
  rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma planePt_dist_eq {x₁ y₁ x₂ y₂ d : ℝ} (hd : 0 ≤ d)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 / 3 = d ^ 2) :
    dist (planePt x₁ y₁) (planePt x₂ y₂) = d :=
  (sq_eq_sq₀ dist_nonneg hd).mp ((planePt_dist_sq x₁ y₁ x₂ y₂).trans h)

private lemma planePt_mem_sphere {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 / 3 = r ^ 2) :
    planePt x y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  rw [mem_sphere_zero_iff_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp ((planePt_norm_sq x y).trans h)

private lemma convex_planePt (t x₁ y₁ x₂ y₂ : ℝ) :
    (1 - t) • planePt x₁ y₁ + t • planePt x₂ y₂ =
      planePt ((1 - t) * x₁ + t * x₂) ((1 - t) * y₁ + t * y₂) := by
  ext i
  fin_cases i <;> simp [planePt, add_div, mul_div_assoc]

private lemma cospherical_four_of_range {α : Type*} {f : α → EuclideanSpace ℝ (Fin 2)}
    (hf : EuclideanGeometry.Cospherical (Set.range f)) (i j k l : α) :
    EuclideanGeometry.Cospherical ({f i, f j, f k, f l} : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine hf.subset ?_
  rintro x (rfl | rfl | rfl | rfl)
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩
  · exact ⟨k, rfl⟩
  · exact ⟨l, rfl⟩

private lemma angle_eq_pi_of_convex {a c : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hac : a ≠ c) :
    EuclideanGeometry.angle a ((1 - t) • a + t • c) c = Real.pi := by
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle_eq_pi_iff]
  have hsub : a - ((1 - t) • a + t • c) = t • (a - c) := by module
  have hsub2 : c - ((1 - t) • a + t • c) = (-(1 - t)) • (a - c) := by module
  refine ⟨?_, -(1 - t) / t, div_neg_of_neg_of_pos (by linarith) ht0, ?_⟩
  · rw [vsub_eq_sub, hsub]
    exact smul_ne_zero ht0.ne' (sub_ne_zero.mpr hac)
  · rw [vsub_eq_sub, vsub_eq_sub, hsub, hsub2, smul_smul, div_mul_cancel₀ _ ht0.ne']

private lemma integralDistanceGraph_adj_of_pos {p q : EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    (hn : 0 < n) (hd : dist p q = n) : integralDistanceGraph.Adj p q := by
  refine ⟨fun hpq => ?_, n, hd⟩
  subst hpq
  rw [dist_self] at hd
  exact absurd hd.symm (Nat.cast_ne_zero.mpr hn.ne')

private lemma oddDistanceGraph_adj_of_odd {p q : EuclideanSpace ℝ (Fin 2)} {k : ℕ}
    (hk : Odd k) (hd : dist p q = k) : oddDistanceGraph.Adj p q :=
  ⟨k, hk, hd⟩

private lemma not_oddDistanceGraph_adj_of_even {p q : EuclideanSpace ℝ (Fin 2)} {m : ℕ}
    (hm : Even m) (hd : dist p q = m) : ¬oddDistanceGraph.Adj p q := by
  rintro ⟨k, hk, hdk⟩
  rw [hd] at hdk
  have hnat : m = k := Nat.cast_injective hdk
  subst hnat
  exact (Nat.not_even_iff_odd.mpr hk) hm

/-! ### Six-Point Cyclic Configuration (First Construction) -/

private def fig1Coord : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 98)
  | ⟨1, _⟩ => (-49, -49)
  | ⟨2, _⟩ => (49, -49)
  | ⟨3, _⟩ => (-39, 71)
  | ⟨4, _⟩ => (-16, -94)
  | ⟨5, _⟩ => (55, 23)

/-- The six points $A_1, A_2, A_3, B_1, B_2, B_3$ (indexed by `0..5`) on the circle of radius
$7 / \sqrt{3}$ centered at the origin. -/
noncomputable def fig1Point : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => planePt 0 7
  | ⟨1, _⟩ => planePt (-7 / 2) (-7 / 2)
  | ⟨2, _⟩ => planePt (7 / 2) (-7 / 2)
  | ⟨3, _⟩ => planePt (-39 / 14) (71 / 14)
  | ⟨4, _⟩ => planePt (-8 / 7) (-47 / 7)
  | ⟨5, _⟩ => planePt (55 / 14) (23 / 14)

private lemma fig1Point_eq_coord (i : Fin 6) :
    fig1Point i = planePt ((fig1Coord i).1 / 14 : ℝ) ((fig1Coord i).2 / 14 : ℝ) := by
  fin_cases i <;>
    simp only [fig1Point, fig1Coord, Int.cast_zero, Int.cast_neg, Int.cast_ofNat] <;>
    congr 1 <;> norm_num

private lemma smul_planePt (c x y : ℝ) : c • planePt x y = planePt (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp [planePt, mul_div_assoc]

private lemma fig1Coord_on_circle :
    ∀ i : Fin 6, 3 * (fig1Coord i).1 ^ 2 + (fig1Coord i).2 ^ 2 = 14 ^ 2 * 7 ^ 2 := by
  decide

/-- All six points `fig1Point i` lie on the circle centered at `0` of radius $7 / \sqrt{3}$. -/
theorem fig1_on_circle (i : Fin 6) : fig1Point i ∈ Metric.sphere 0 (7 / Real.sqrt 3) := by
  have hr : (0 : ℝ) ≤ 7 / Real.sqrt 3 := by positivity
  have hsq : (7 / Real.sqrt 3) ^ 2 = 49 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hc :
      (3 : ℝ) * ((fig1Coord i).1 : ℝ) ^ 2 + ((fig1Coord i).2 : ℝ) ^ 2 = 14 ^ 2 * 7 ^ 2 := by
    exact_mod_cast fig1Coord_on_circle i
  rw [fig1Point_eq_coord i]
  refine planePt_mem_sphere hr ?_
  rw [hsq]; linarith [hc]

/-- The six points of `fig1Point` are cospherical. -/
theorem fig1_cospherical : EuclideanGeometry.Cospherical (Set.range fig1Point) := by
  refine ⟨0, 7 / Real.sqrt 3, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact Metric.mem_sphere.mp (fig1_on_circle i)

private def fig1DistNat (i j : Fin 6) : ℕ :=
  if i = j then 0
  else if (i.val < 3 ∧ j.val < 3) ∨ (3 ≤ i.val ∧ 3 ≤ j.val) then 7
  else
    let a := min i.val j.val
    let b := max i.val j.val - 3
    if a = b then 3
    else if (b + 1) % 3 = a then 5
    else 8

private lemma fig1Coord_distSq :
    ∀ i j : Fin 6,
      3 * ((fig1Coord i).1 - (fig1Coord j).1) ^ 2 + ((fig1Coord i).2 - (fig1Coord j).2) ^ 2 =
        3 * 14 ^ 2 * (fig1DistNat i j : ℤ) ^ 2 := by
  decide

private lemma dist_fig1Point (i j : Fin 6) :
    dist (fig1Point i) (fig1Point j) = (fig1DistNat i j : ℝ) := by
  have hc :
      (3 : ℝ) * (((fig1Coord i).1 : ℝ) - ((fig1Coord j).1 : ℝ)) ^ 2 +
          (((fig1Coord i).2 : ℝ) - ((fig1Coord j).2 : ℝ)) ^ 2 =
        3 * 14 ^ 2 * ((fig1DistNat i j : ℝ)) ^ 2 := by
    exact_mod_cast fig1Coord_distSq i j
  rw [fig1Point_eq_coord i, fig1Point_eq_coord j]
  refine planePt_dist_eq (Nat.cast_nonneg _) ?_
  linarith [hc]

private lemma fig1DistNat_pos_of_ne : ∀ i j : Fin 6, i ≠ j → 0 < fig1DistNat i j := by decide

private lemma fig1Point_injective : Function.Injective fig1Point := by
  intro i j h
  by_contra hne
  have hd := dist_fig1Point i j
  rw [h, dist_self] at hd
  exact absurd hd.symm (Nat.cast_ne_zero.mpr (fig1DistNat_pos_of_ne i j hne).ne')

/-- The equilateral triangle $A_1 A_2 A_3$ has side length $7$. -/
theorem fig1_dist_A :
    dist (fig1Point 0) (fig1Point 1) = 7 ∧
    dist (fig1Point 1) (fig1Point 2) = 7 ∧
    dist (fig1Point 2) (fig1Point 0) = 7 := by
  simp only [dist_fig1Point]; norm_num [fig1DistNat]

/-- The equilateral triangle $B_1 B_2 B_3$ has side length $7$. -/
theorem fig1_dist_B :
    dist (fig1Point 3) (fig1Point 4) = 7 ∧
    dist (fig1Point 4) (fig1Point 5) = 7 ∧
    dist (fig1Point 5) (fig1Point 3) = 7 := by
  simp only [dist_fig1Point]; norm_num [fig1DistNat]

/-- The pairs $(B_1, A_1)$, $(B_2, A_2)$, and $(B_3, A_3)$ are at distance $3$. -/
theorem fig1_dist_AB_three :
    dist (fig1Point 3) (fig1Point 0) = 3 ∧
    dist (fig1Point 4) (fig1Point 1) = 3 ∧
    dist (fig1Point 5) (fig1Point 2) = 3 := by
  simp only [dist_fig1Point]; norm_num [fig1DistNat]

/-- The pairs $(B_1, A_2)$, $(B_2, A_3)$, and $(B_3, A_1)$ are at distance $5$. -/
theorem fig1_dist_AB_five :
    dist (fig1Point 3) (fig1Point 1) = 5 ∧
    dist (fig1Point 4) (fig1Point 2) = 5 ∧
    dist (fig1Point 5) (fig1Point 0) = 5 := by
  simp only [dist_fig1Point]; norm_num [fig1DistNat]

/-- The pairs $(B_2, A_1)$, $(B_3, A_2)$, and $(B_1, A_3)$ are at distance $8$. -/
theorem fig1_dist_AB_eight :
    dist (fig1Point 4) (fig1Point 0) = 8 ∧
    dist (fig1Point 5) (fig1Point 1) = 8 ∧
    dist (fig1Point 3) (fig1Point 2) = 8 := by
  simp only [dist_fig1Point]; norm_num [fig1DistNat]

/-- Ptolemy's theorem on the cyclic quadrilateral $A_1 A_2 B_2 A_3$: the four vertices are
cospherical, $A_1 A_2 \cdot B_2 A_3 + A_2 B_2 \cdot A_3 A_1 = A_1 B_2 \cdot A_2 A_3$
($7 \cdot 5 + 3 \cdot 7 = 8 \cdot 7$), and $|B_2 A_1| = 8$. -/
theorem fig1_ptolemy_B2_A1 :
    EuclideanGeometry.Cospherical
      ({fig1Point 0, fig1Point 1, fig1Point 4, fig1Point 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    dist (fig1Point 0) (fig1Point 1) * dist (fig1Point 4) (fig1Point 2) +
      dist (fig1Point 1) (fig1Point 4) * dist (fig1Point 2) (fig1Point 0) =
    dist (fig1Point 0) (fig1Point 4) * dist (fig1Point 1) (fig1Point 2) ∧
    dist (fig1Point 4) (fig1Point 0) = 8 := by
  have hcosph := cospherical_four_of_range fig1_cospherical 0 1 4 2
  let p : EuclideanSpace ℝ (Fin 2) := planePt (-7 / 8) (-7 / 2)
  have h0 : fig1Point 0 = planePt 0 7 := rfl
  have h1 : fig1Point 1 = planePt (-7 / 2) (-7 / 2) := rfl
  have h2 : fig1Point 2 = planePt (7 / 2) (-7 / 2) := rfl
  have h4 : fig1Point 4 = planePt (-8 / 7) (-47 / 7) := rfl
  have hp1 : (1 - (49 / 64 : ℝ)) • fig1Point 0 + (49 / 64 : ℝ) • fig1Point 4 = p := by
    rw [h0, h4, convex_planePt]; norm_num [p]
  have hp2 : (1 - (3 / 8 : ℝ)) • fig1Point 1 + (3 / 8 : ℝ) • fig1Point 2 = p := by
    rw [h1, h2, convex_planePt]; norm_num [p]
  have hapc : EuclideanGeometry.angle (fig1Point 0) p (fig1Point 4) = Real.pi := by
    rw [← hp1]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig1Point_injective.ne (by decide))
  have hbpd : EuclideanGeometry.angle (fig1Point 1) p (fig1Point 2) = Real.pi := by
    rw [← hp2]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig1Point_injective.ne (by decide))
  exact ⟨hcosph,
    EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph hapc hbpd,
    fig1_dist_AB_eight.1⟩

private def fig1K222Vert (v : Fin 3 × Fin 2) : Fin 6 :=
  ⟨3 * v.2.val + (v.1.val + v.2.val) % 3, by omega⟩

private lemma fig1K222Vert_injective : Function.Injective fig1K222Vert := by decide

private lemma fig1K222Vert_odd :
    ∀ u v : Fin 3 × Fin 2, u.1 ≠ v.1 → Odd (fig1DistNat (fig1K222Vert u) (fig1K222Vert v)) := by
  decide

private lemma fig1K222Vert_even :
    ∀ u v : Fin 3 × Fin 2, u.1 = v.1 → Even (fig1DistNat (fig1K222Vert u) (fig1K222Vert v)) := by
  decide

/-- Induced embedding of $K_{2,2,2}$ into `oddDistanceGraph` via the three parts $\{A_1, B_2\}$,
$\{A_2, B_3\}$, and $\{A_3, B_1\}$ (within-part distance $8$, cross-part distances in
$\{3, 5, 7\}$). -/
noncomputable def fig1_odd_K222 : SimpleGraph.completeEquipartiteGraph 3 2 ↪g oddDistanceGraph where
  toFun v := fig1Point (fig1K222Vert v)
  inj' := fig1Point_injective.comp fig1K222Vert_injective
  map_rel_iff' {u v} := by
    rw [SimpleGraph.completeEquipartiteGraph_adj]
    refine ⟨fun hadj heq => ?_, fun hne => ?_⟩
    · exact not_oddDistanceGraph_adj_of_even (fig1K222Vert_even u v heq)
        (dist_fig1Point _ _) hadj
    · exact oddDistanceGraph_adj_of_odd (fig1K222Vert_odd u v hne) (dist_fig1Point _ _)

/-- Induced embedding of the complete graph $K_6$ on `Fin 6` into `integralDistanceGraph` via
`fig1Point`. -/
noncomputable def fig1_integral_K6 : (⊤ : SimpleGraph (Fin 6)) ↪g integralDistanceGraph where
  toFun := fig1Point
  inj' := fig1Point_injective
  map_rel_iff' {i j} := by
    rw [SimpleGraph.top_adj]
    refine ⟨fun hne hij => hne.1 (congrArg fig1Point hij), fun hne => ?_⟩
    exact integralDistanceGraph_adj_of_pos (fig1DistNat_pos_of_ne i j hne) (dist_fig1Point i j)

/-- The six-point configuration `Set.range fig1Point` is an integral distance set. -/
theorem fig1_isIntegralDistanceSet :
    PaperLib.EuclideanGeometry.IsIntegralDistanceSet (Set.range fig1Point) := by
  rw [PaperLib.EuclideanGeometry.isIntegralDistanceSet_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨(fig1DistNat i j : ℤ), by simpa using dist_fig1Point i j⟩

private def fig1CycleVert : Fin 5 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5

private lemma fig1CycleVert_injective : Function.Injective fig1CycleVert := by decide

private lemma fig1CycleVert_odd :
    ∀ i j : Fin 5, (SimpleGraph.cycleGraph 5).Adj i j →
      Odd (fig1DistNat (fig1CycleVert i) (fig1CycleVert j)) := by
  decide

private def fig1WheelVert : Option (Fin 5) → Fin 6
  | none => 4
  | some i => fig1CycleVert i

private lemma fig1WheelVert_injective : Function.Injective fig1WheelVert := by decide

private lemma fig1CycleVert_hub_pos :
    ∀ i : Fin 5, 0 < fig1DistNat 4 (fig1CycleVert i) := by
  decide

/-- The $5$-cycle $A_1 - B_1 - A_2 - A_3 - B_3 - A_1$ in `oddDistanceGraph` (edges of odd lengths
$3, 5, 7, 3, 5$). -/
noncomputable def fig1_fiveCycle_odd : SimpleGraph.cycleGraph 5 →g oddDistanceGraph where
  toFun i := fig1Point (fig1CycleVert i)
  map_rel' {i j} hadj :=
    oddDistanceGraph_adj_of_odd (fig1CycleVert_odd i j hadj) (dist_fig1Point _ _)

/-- The vertex map of `fig1_fiveCycle_odd` is injective. -/
theorem fig1_fiveCycle_odd_injective : Function.Injective fig1_fiveCycle_odd :=
  fig1Point_injective.comp fig1CycleVert_injective

private def fig1Partner : Fin 6 → Fin 6
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1

private lemma fig1DistNat_even_cases :
    ∀ a b : Fin 6, Even (fig1DistNat a b) → b = a ∨ b = fig1Partner a := by
  decide

/-- No $5$-subset of `fig1Point` induces `SimpleGraph.cycleGraph 5` in `oddDistanceGraph`
(because non-edges in `fig1Point` form a $3$-edge matching, whereas `cycleGraph 5` has $5$
non-edges). -/
theorem fig1_fiveCycle_not_induced :
    ¬∃ f : SimpleGraph.cycleGraph 5 ↪g oddDistanceGraph, ∀ i, f i ∈ Set.range fig1Point := by
  rintro ⟨f, hf⟩
  choose g hg using hf
  have hpartner : ∀ i : Fin 5, ¬(SimpleGraph.cycleGraph 5).Adj 0 i → i ≠ 0 →
      g i = fig1Partner (g 0) := by
    intro i hnot hi0
    have hnot' : ¬oddDistanceGraph.Adj (fig1Point (g 0)) (fig1Point (g i)) := by
      rw [hg 0, hg i]
      exact fun hadj => hnot (f.map_rel_iff.mp hadj)
    have heven : Even (fig1DistNat (g 0) (g i)) := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      exact hnot' (oddDistanceGraph_adj_of_odd hodd (dist_fig1Point (g 0) (g i)))
    rcases fig1DistNat_even_cases (g 0) (g i) heven with h0 | hp
    · exact absurd (f.injective ((hg 0).symm.trans (h0 ▸ hg i))) hi0.symm
    · exact hp
  have hg2 : g 2 = fig1Partner (g 0) := hpartner 2 (by decide) (by decide)
  have hg3 : g 3 = fig1Partner (g 0) := hpartner 3 (by decide) (by decide)
  have hf23 : f 2 = f 3 := by rw [← hg 2, ← hg 3, hg2, hg3]
  exact absurd (f.injective hf23) (by decide)

/-- Embedding of the $5$-wheel $W_5$ into `integralDistanceGraph` with hub $B_2$ and rim
$A_1 - B_1 - A_2 - A_3 - B_3 - A_1$. -/
noncomputable def fig1_integral_fiveWheel :
    SimpleGraph.wheelGraph 5 →g integralDistanceGraph where
  toFun x := fig1Point (fig1WheelVert x)
  map_rel' := by
    rintro (_ | i) (_ | j) h
    · exact absurd h id
    · exact integralDistanceGraph_adj_of_pos (fig1CycleVert_hub_pos j) (dist_fig1Point _ _)
    · exact (integralDistanceGraph_adj_of_pos (fig1CycleVert_hub_pos i)
        (dist_fig1Point _ _)).symm
    · exact oddDistanceGraph_le_integralDistanceGraph (fig1_fiveCycle_odd.map_rel' h)

/-- The vertex map of `fig1_integral_fiveWheel` is injective. -/
theorem fig1_integral_fiveWheel_injective : Function.Injective fig1_integral_fiveWheel :=
  fig1Point_injective.comp fig1WheelVert_injective

/-- The hub $B_2$ has odd distances $7, 3, 5, 7$ to $B_1, A_2, A_3, B_3$ (hence is adjacent to
all four in `oddDistanceGraph`) and even distance $8$ to $A_1$ (hence is non-adjacent to $A_1$ in
`oddDistanceGraph` while adjacent in `integralDistanceGraph`). -/
theorem fig1_B2_odd_to_four_cycle_verts :
    (dist (fig1Point 4) (fig1Point 3) = 7 ∧ oddDistanceGraph.Adj (fig1Point 4) (fig1Point 3)) ∧
    (dist (fig1Point 4) (fig1Point 1) = 3 ∧ oddDistanceGraph.Adj (fig1Point 4) (fig1Point 1)) ∧
    (dist (fig1Point 4) (fig1Point 2) = 5 ∧ oddDistanceGraph.Adj (fig1Point 4) (fig1Point 2)) ∧
    (dist (fig1Point 4) (fig1Point 5) = 7 ∧ oddDistanceGraph.Adj (fig1Point 4) (fig1Point 5)) ∧
    (dist (fig1Point 4) (fig1Point 0) = 8 ∧ Even 8 ∧
      ¬oddDistanceGraph.Adj (fig1Point 4) (fig1Point 0) ∧
      integralDistanceGraph.Adj (fig1Point 4) (fig1Point 0)) := by
  have hd43 : dist (fig1Point 4) (fig1Point 3) = 7 := by rw [dist_comm]; exact fig1_dist_B.1
  have hd41 : dist (fig1Point 4) (fig1Point 1) = 3 := fig1_dist_AB_three.2.1
  have hd42 : dist (fig1Point 4) (fig1Point 2) = 5 := fig1_dist_AB_five.2.1
  have hd45 : dist (fig1Point 4) (fig1Point 5) = 7 := fig1_dist_B.2.1
  have hd40 : dist (fig1Point 4) (fig1Point 0) = 8 := fig1_dist_AB_eight.1
  exact ⟨⟨hd43, oddDistanceGraph_adj_of_odd (by decide) hd43⟩,
    ⟨hd41, oddDistanceGraph_adj_of_odd (by decide) hd41⟩,
    ⟨hd42, oddDistanceGraph_adj_of_odd (by decide) hd42⟩,
    ⟨hd45, oddDistanceGraph_adj_of_odd (by decide) hd45⟩,
    ⟨hd40, by decide, not_oddDistanceGraph_adj_of_even (by decide) hd40,
      integralDistanceGraph_adj_of_pos (by decide) hd40⟩⟩

/-! ### Nine-Point Cyclic Configuration (Second Construction) -/

private def fig2Coord : Fin 9 → ℤ × ℤ
  | ⟨0, _⟩ => (0, 4802)
  | ⟨1, _⟩ => (-2401, -2401)
  | ⟨2, _⟩ => (2401, -2401)
  | ⟨3, _⟩ => (-1911, 3479)
  | ⟨4, _⟩ => (-784, -4606)
  | ⟨5, _⟩ => (2695, 1127)
  | ⟨6, _⟩ => (-2769, 239)
  | ⟨7, _⟩ => (1265, -4273)
  | ⟨8, _⟩ => (1504, 4034)

/-- The nine points $A_1, A_2, A_3, B_1, B_2, B_3, C_1, C_2, C_3$ (indexed by `0..8`) on the
circle of radius $49 / \sqrt{3}$ centered at the origin, obtained by scaling `fig1Point` by $7$
and adjoining $C_1, C_2, C_3$. -/
noncomputable def fig2Point : Fin 9 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => (7 : ℝ) • fig1Point 0
  | ⟨1, _⟩ => (7 : ℝ) • fig1Point 1
  | ⟨2, _⟩ => (7 : ℝ) • fig1Point 2
  | ⟨3, _⟩ => (7 : ℝ) • fig1Point 3
  | ⟨4, _⟩ => (7 : ℝ) • fig1Point 4
  | ⟨5, _⟩ => (7 : ℝ) • fig1Point 5
  | ⟨6, _⟩ => planePt (-2769 / 98) (239 / 98)
  | ⟨7, _⟩ => planePt (1265 / 98) (-4273 / 98)
  | ⟨8, _⟩ => planePt (752 / 49) (2017 / 49)

private lemma fig2Point_eq_coord (i : Fin 9) :
    fig2Point i = planePt ((fig2Coord i).1 / 98 : ℝ) ((fig2Coord i).2 / 98 : ℝ) := by
  fin_cases i
  all_goals
    first
    | (dsimp only [fig2Point, fig2Coord]; rw [fig1Point_eq_coord, smul_planePt];
        congr 1 <;> simp [fig1Coord] <;> norm_num)
    | (simp only [fig2Point, fig2Coord, Int.cast_neg, Int.cast_ofNat];
        first | done | (congr 1 <;> norm_num))

private lemma fig2Coord_on_circle :
    ∀ i : Fin 9, 3 * (fig2Coord i).1 ^ 2 + (fig2Coord i).2 ^ 2 = 98 ^ 2 * 49 ^ 2 := by
  decide

/-- All nine points `fig2Point i` lie on the circle centered at `0` of radius $49 / \sqrt{3}$. -/
theorem fig2_on_circle (i : Fin 9) : fig2Point i ∈ Metric.sphere 0 (49 / Real.sqrt 3) := by
  have hr : (0 : ℝ) ≤ 49 / Real.sqrt 3 := by positivity
  have hsq : (49 / Real.sqrt 3) ^ 2 = 2401 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hc :
      (3 : ℝ) * ((fig2Coord i).1 : ℝ) ^ 2 + ((fig2Coord i).2 : ℝ) ^ 2 = 98 ^ 2 * 49 ^ 2 := by
    exact_mod_cast fig2Coord_on_circle i
  rw [fig2Point_eq_coord i]
  refine planePt_mem_sphere hr ?_
  rw [hsq]; linarith [hc]

/-- The nine points of `fig2Point` are cospherical. -/
theorem fig2_cospherical : EuclideanGeometry.Cospherical (Set.range fig2Point) := by
  refine ⟨0, 49 / Real.sqrt 3, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact Metric.mem_sphere.mp (fig2_on_circle i)

private def fig2DistNat (i j : Fin 9) : ℕ :=
  if i = j then 0
  else if h : i.val < 6 ∧ j.val < 6 then
    7 * fig1DistNat ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if 6 ≤ i.val ∧ 6 ≤ j.val then 49
  else
    let p := min i.val j.val
    let c := max i.val j.val - 6
    if p < 3 then
      if p = c then 39
      else if (p + 1) % 3 = c then 55
      else 16
    else
      let b := p - 3
      if b = c then 21
      else if (b + 1) % 3 = c then 56
      else 35

private lemma fig2Coord_distSq :
    ∀ i j : Fin 9,
      3 * ((fig2Coord i).1 - (fig2Coord j).1) ^ 2 + ((fig2Coord i).2 - (fig2Coord j).2) ^ 2 =
        3 * 98 ^ 2 * (fig2DistNat i j : ℤ) ^ 2 := by
  decide

private lemma dist_fig2Point (i j : Fin 9) :
    dist (fig2Point i) (fig2Point j) = (fig2DistNat i j : ℝ) := by
  have hc :
      (3 : ℝ) * (((fig2Coord i).1 : ℝ) - ((fig2Coord j).1 : ℝ)) ^ 2 +
          (((fig2Coord i).2 : ℝ) - ((fig2Coord j).2 : ℝ)) ^ 2 =
        3 * 98 ^ 2 * ((fig2DistNat i j : ℝ)) ^ 2 := by
    exact_mod_cast fig2Coord_distSq i j
  rw [fig2Point_eq_coord i, fig2Point_eq_coord j]
  refine planePt_dist_eq (Nat.cast_nonneg _) ?_
  linarith [hc]

private lemma fig2DistNat_pos_of_ne : ∀ i j : Fin 9, i ≠ j → 0 < fig2DistNat i j := by decide

private lemma fig2Point_injective : Function.Injective fig2Point := by
  intro i j h
  by_contra hne
  have hd := dist_fig2Point i j
  rw [h, dist_self] at hd
  exact absurd hd.symm (Nat.cast_ne_zero.mpr (fig2DistNat_pos_of_ne i j hne).ne')

/-- The equilateral triangle $A_1 A_2 A_3$ in the second construction has side length $49$. -/
theorem fig2_dist_A :
    dist (fig2Point 0) (fig2Point 1) = 49 ∧
    dist (fig2Point 1) (fig2Point 2) = 49 ∧
    dist (fig2Point 2) (fig2Point 0) = 49 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat, fig1DistNat]

/-- The equilateral triangle $B_1 B_2 B_3$ in the second construction has side length $49$. -/
theorem fig2_dist_B :
    dist (fig2Point 3) (fig2Point 4) = 49 ∧
    dist (fig2Point 4) (fig2Point 5) = 49 ∧
    dist (fig2Point 5) (fig2Point 3) = 49 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat, fig1DistNat]

/-- The equilateral triangle $C_1 C_2 C_3$ has side length $49$. -/
theorem fig2_dist_C :
    dist (fig2Point 6) (fig2Point 7) = 49 ∧
    dist (fig2Point 7) (fig2Point 8) = 49 ∧
    dist (fig2Point 8) (fig2Point 6) = 49 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(A_1, B_1)$, $(A_2, B_2)$, and $(A_3, B_3)$ are at distance $21$. -/
theorem fig2_dist_AB_twentyOne :
    dist (fig2Point 0) (fig2Point 3) = 21 ∧
    dist (fig2Point 1) (fig2Point 4) = 21 ∧
    dist (fig2Point 2) (fig2Point 5) = 21 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat, fig1DistNat]

/-- The pairs $(B_1, A_2)$, $(B_2, A_3)$, and $(B_3, A_1)$ are at distance $35$. -/
theorem fig2_dist_AB_thirtyFive :
    dist (fig2Point 3) (fig2Point 1) = 35 ∧
    dist (fig2Point 4) (fig2Point 2) = 35 ∧
    dist (fig2Point 5) (fig2Point 0) = 35 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat, fig1DistNat]

/-- The pairs $(A_1, B_2)$, $(A_2, B_3)$, and $(A_3, B_1)$ are at distance $56$. -/
theorem fig2_dist_AB_fiftySix :
    dist (fig2Point 0) (fig2Point 4) = 56 ∧
    dist (fig2Point 1) (fig2Point 5) = 56 ∧
    dist (fig2Point 2) (fig2Point 3) = 56 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat, fig1DistNat]

/-- The pairs $(A_1, C_3)$, $(A_3, C_2)$, and $(A_2, C_1)$ are at distance $16$. -/
theorem fig2_dist_AC_sixteen :
    dist (fig2Point 0) (fig2Point 8) = 16 ∧
    dist (fig2Point 2) (fig2Point 7) = 16 ∧
    dist (fig2Point 1) (fig2Point 6) = 16 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(C_3, A_3)$, $(A_2, C_2)$, and $(A_1, C_1)$ are at distance $39$. -/
theorem fig2_dist_AC_thirtyNine :
    dist (fig2Point 8) (fig2Point 2) = 39 ∧
    dist (fig2Point 1) (fig2Point 7) = 39 ∧
    dist (fig2Point 0) (fig2Point 6) = 39 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(A_1, C_2)$, $(A_2, C_3)$, and $(A_3, C_1)$ are at distance $55$. -/
theorem fig2_dist_AC_fiftyFive :
    dist (fig2Point 0) (fig2Point 7) = 55 ∧
    dist (fig2Point 1) (fig2Point 8) = 55 ∧
    dist (fig2Point 2) (fig2Point 6) = 55 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(B_3, C_3)$, $(B_2, C_2)$, and $(B_1, C_1)$ are at distance $21$. -/
theorem fig2_dist_BC_twentyOne :
    dist (fig2Point 5) (fig2Point 8) = 21 ∧
    dist (fig2Point 4) (fig2Point 7) = 21 ∧
    dist (fig2Point 3) (fig2Point 6) = 21 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(B_2, C_1)$, $(B_1, C_3)$, and $(B_3, C_2)$ are at distance $35$. -/
theorem fig2_dist_BC_thirtyFive :
    dist (fig2Point 4) (fig2Point 6) = 35 ∧
    dist (fig2Point 3) (fig2Point 8) = 35 ∧
    dist (fig2Point 5) (fig2Point 7) = 35 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- The pairs $(B_1, C_2)$, $(B_2, C_3)$, and $(C_1, B_3)$ are at distance $56$ (rather than
$55$). -/
theorem fig2_dist_BC_eq_56 :
    dist (fig2Point 3) (fig2Point 7) = 56 ∧
    dist (fig2Point 4) (fig2Point 8) = 56 ∧
    dist (fig2Point 6) (fig2Point 5) = 56 := by
  simp only [dist_fig2Point]; norm_num [fig2DistNat]

/-- Ptolemy's theorem on the cyclic quadrilateral $A_1 C_3 B_3 A_3$: the four vertices are
cospherical, $A_1 C_3 \cdot B_3 A_3 + C_3 B_3 \cdot A_3 A_1 = A_1 B_3 \cdot C_3 A_3$
($16 \cdot 21 + 21 \cdot 49 = 35 \cdot 39$), confirming $|B_3 C_3| = 21$. -/
theorem fig2_ptolemy_B3_C3 :
    EuclideanGeometry.Cospherical
      ({fig2Point 0, fig2Point 8, fig2Point 5, fig2Point 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    dist (fig2Point 0) (fig2Point 8) * dist (fig2Point 5) (fig2Point 2) +
      dist (fig2Point 8) (fig2Point 5) * dist (fig2Point 2) (fig2Point 0) =
    dist (fig2Point 0) (fig2Point 5) * dist (fig2Point 8) (fig2Point 2) ∧
    dist (fig2Point 5) (fig2Point 8) = 21 := by
  have hcosph := cospherical_four_of_range fig2_cospherical 0 8 5 2
  let p : EuclideanSpace ℝ (Fin 2) := planePt (88 / 5) 25
  have hp1 : (1 - (16 / 25 : ℝ)) • fig2Point 0 + (16 / 25 : ℝ) • fig2Point 5 = p := by
    rw [fig2Point_eq_coord 0, fig2Point_eq_coord 5, convex_planePt]
    norm_num [fig2Coord, p]
  have hp2 : (1 - (16 / 65 : ℝ)) • fig2Point 8 + (16 / 65 : ℝ) • fig2Point 2 = p := by
    rw [fig2Point_eq_coord 8, fig2Point_eq_coord 2, convex_planePt]
    norm_num [fig2Coord, p]
  have hapc : EuclideanGeometry.angle (fig2Point 0) p (fig2Point 5) = Real.pi := by
    rw [← hp1]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig2Point_injective.ne (by decide))
  have hbpd : EuclideanGeometry.angle (fig2Point 8) p (fig2Point 2) = Real.pi := by
    rw [← hp2]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig2Point_injective.ne (by decide))
  exact ⟨hcosph,
    EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph hapc hbpd,
    fig2_dist_BC_twentyOne.1⟩

/-- Caption discrepancy for the second figure: $|B_1 C_2| \neq 55$, $|B_2 C_3| \neq 55$, and
$|C_1 B_3| \neq 55$ (each equals $56$), confirmed by Ptolemy's theorem on the cyclic quadrilateral
$C_3 A_1 B_2 A_3$: $C_3 A_1 \cdot B_2 A_3 + A_1 B_2 \cdot A_3 C_3 = C_3 B_2 \cdot A_1 A_3$
($16 \cdot 35 + 56 \cdot 39 = 56 \cdot 49$). -/
theorem fig2_caption_discrepancy :
    dist (fig2Point 3) (fig2Point 7) ≠ 55 ∧
    dist (fig2Point 4) (fig2Point 8) ≠ 55 ∧
    dist (fig2Point 6) (fig2Point 5) ≠ 55 ∧
    EuclideanGeometry.Cospherical
      ({fig2Point 8, fig2Point 0, fig2Point 4, fig2Point 2} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    dist (fig2Point 8) (fig2Point 0) * dist (fig2Point 4) (fig2Point 2) +
      dist (fig2Point 0) (fig2Point 4) * dist (fig2Point 2) (fig2Point 8) =
    dist (fig2Point 8) (fig2Point 4) * dist (fig2Point 0) (fig2Point 2) := by
  have hcosph := cospherical_four_of_range fig2_cospherical 8 0 4 2
  let p : EuclideanSpace ℝ (Fin 2) := planePt (3136 / 323) (6419 / 323)
  have hp1 : (1 - (78 / 323 : ℝ)) • fig2Point 8 + (78 / 323 : ℝ) • fig2Point 4 = p := by
    rw [fig2Point_eq_coord 8, fig2Point_eq_coord 4, convex_planePt]
    norm_num [fig2Coord, p]
  have hp2 : (1 - (128 / 323 : ℝ)) • fig2Point 0 + (128 / 323 : ℝ) • fig2Point 2 = p := by
    rw [fig2Point_eq_coord 0, fig2Point_eq_coord 2, convex_planePt]
    norm_num [fig2Coord, p]
  have hapc : EuclideanGeometry.angle (fig2Point 8) p (fig2Point 4) = Real.pi := by
    rw [← hp1]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig2Point_injective.ne (by decide))
  have hbpd : EuclideanGeometry.angle (fig2Point 0) p (fig2Point 2) = Real.pi := by
    rw [← hp2]
    exact angle_eq_pi_of_convex (by norm_num) (by norm_num) (fig2Point_injective.ne (by decide))
  refine ⟨?_, ?_, ?_, hcosph,
    EuclideanGeometry.mul_dist_add_mul_dist_eq_mul_dist_of_cospherical hcosph hapc hbpd⟩
  · rw [fig2_dist_BC_eq_56.1]; norm_num
  · rw [fig2_dist_BC_eq_56.2.1]; norm_num
  · rw [fig2_dist_BC_eq_56.2.2]; norm_num

private def fig2K333Vert (v : Fin 3 × Fin 3) : Fin 9 :=
  ⟨3 * v.2.val + (v.1.val + v.2.val) % 3, by omega⟩

private lemma fig2K333Vert_injective : Function.Injective fig2K333Vert := by decide

private lemma fig2K333Vert_odd :
    ∀ u v : Fin 3 × Fin 3, u.1 ≠ v.1 → Odd (fig2DistNat (fig2K333Vert u) (fig2K333Vert v)) := by
  decide

private lemma fig2K333Vert_even :
    ∀ u v : Fin 3 × Fin 3, u.1 = v.1 → Even (fig2DistNat (fig2K333Vert u) (fig2K333Vert v)) := by
  decide

/-- Induced embedding of $K_{3,3,3}$ into `oddDistanceGraph` via the three parts
$\{A_1, B_2, C_3\}$, $\{A_2, B_3, C_1\}$, and $\{A_3, B_1, C_2\}$ (within-part distances in
$\{16, 56\}$, cross-part distances in $\{21, 35, 39, 49, 55\}$). -/
noncomputable def fig2_odd_K333 : SimpleGraph.completeEquipartiteGraph 3 3 ↪g oddDistanceGraph where
  toFun v := fig2Point (fig2K333Vert v)
  inj' := fig2Point_injective.comp fig2K333Vert_injective
  map_rel_iff' {u v} := by
    rw [SimpleGraph.completeEquipartiteGraph_adj]
    refine ⟨fun hadj heq => ?_, fun hne => ?_⟩
    · exact not_oddDistanceGraph_adj_of_even (fig2K333Vert_even u v heq)
        (dist_fig2Point _ _) hadj
    · exact oddDistanceGraph_adj_of_odd (fig2K333Vert_odd u v hne) (dist_fig2Point _ _)

/-- Induced embedding of the complete graph $K_9$ on `Fin 9` into `integralDistanceGraph` via
`fig2Point`. -/
noncomputable def fig2_integral_K9 : (⊤ : SimpleGraph (Fin 9)) ↪g integralDistanceGraph where
  toFun := fig2Point
  inj' := fig2Point_injective
  map_rel_iff' {i j} := by
    rw [SimpleGraph.top_adj]
    refine ⟨fun hne hij => hne.1 (congrArg fig2Point hij), fun hne => ?_⟩
    exact integralDistanceGraph_adj_of_pos (fig2DistNat_pos_of_ne i j hne) (dist_fig2Point i j)

/-- The nine-point configuration `Set.range fig2Point` is an integral distance set. -/
theorem fig2_isIntegralDistanceSet :
    PaperLib.EuclideanGeometry.IsIntegralDistanceSet (Set.range fig2Point) := by
  rw [PaperLib.EuclideanGeometry.isIntegralDistanceSet_def]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact ⟨(fig2DistNat i j : ℤ), by simpa using dist_fig2Point i j⟩

private def wheelGraphHomTop {n : ℕ} (hn : n < 9) :
    SimpleGraph.wheelGraph n →g (⊤ : SimpleGraph (Fin 9)) where
  toFun
    | none => ⟨8, by omega⟩
    | some i => ⟨i.val, by omega⟩
  map_rel' := by
    rintro (_ | i) (_ | j) h
    · exact absurd h id
    · exact Fin.ne_of_val_ne (by dsimp only; omega)
    · exact Fin.ne_of_val_ne (by dsimp only; omega)
    · rw [SimpleGraph.top_adj]
      intro hij
      have hij' : i = j := Fin.ext (Fin.mk.inj hij)
      subst hij'
      exact (SimpleGraph.cycleGraph n).loopless.irrefl i h

private lemma wheelGraphHomTop_injective {n : ℕ} (hn : n < 9) :
    Function.Injective (wheelGraphHomTop hn) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd (Fin.mk.inj h) (by omega)
  · exact absurd (Fin.mk.inj h) (by omega)
  · exact congrArg some (Fin.ext (Fin.mk.inj h))

/-- Embedding of the $5$-wheel $W_5$ into `integralDistanceGraph`, deduced from
`fig2_integral_K9`. -/
noncomputable def fig2_integral_fiveWheel :
    SimpleGraph.wheelGraph 5 →g integralDistanceGraph :=
  fig2_integral_K9.toHom.comp (wheelGraphHomTop (by omega))

/-- The vertex map of `fig2_integral_fiveWheel` is injective. -/
theorem fig2_integral_fiveWheel_injective : Function.Injective fig2_integral_fiveWheel :=
  fig2_integral_K9.injective.comp (wheelGraphHomTop_injective (by omega))

/-- Embedding of the $7$-wheel $W_7$ into `integralDistanceGraph`, deduced from
`fig2_integral_K9`. -/
noncomputable def fig2_integral_sevenWheel :
    SimpleGraph.wheelGraph 7 →g integralDistanceGraph :=
  fig2_integral_K9.toHom.comp (wheelGraphHomTop (by omega))

/-- The vertex map of `fig2_integral_sevenWheel` is injective. -/
theorem fig2_integral_sevenWheel_injective : Function.Injective fig2_integral_sevenWheel :=
  fig2_integral_K9.injective.comp (wheelGraphHomTop_injective (by omega))

end Papers.arxiv_2104_08932
