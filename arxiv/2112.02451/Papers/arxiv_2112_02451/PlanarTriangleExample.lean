module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_02451.NormalizedFeedback

/-!
# Planar Triangle Control Value Set Example and Statement Discrepancy Counterexamples

This module formalizes under standard Lean axioms the planar triangle control-value-set (CVS)
stabilization example, its polyhedral gauge and conic optimization geometry, the enclosing
asymmetric hyperbox with radial scaling factor $M = 5/2$, and formal counterexamples for the
compiled statement discrepancies in Horacio Leyva, Baltazar Aguirre-Hernández, and Jesús F.
Espinoza, *Stabilization of affine systems with polytopic control value sets*
(`arXiv:2112.02451v2`):

1. **Planar triangle CVS $T$ and polyhedral gauge $\phi_T$**: vertices $v_0 = (0, -2)$,
   $v_1 = (\sqrt{3}, 1)$, $v_2 = (-\sqrt{3}, 1)$, convex hull `triangleCVS`, dual normals
   `triangleDualVec`, gauge `triangleGauge`, `cvsSublevel triangleGauge = triangleCVS`,
   compactness, convexity, gauge axioms, and `0 ∈ interior triangleCVS`.
2. **Polytopal cones, support vs. minimizing vertex, and discontinuity**: closed cones
   `triangleCone1`..`3` covering $\mathbb{R}^2$, open interiors, support map
   `triangleSupportVertex`, counterexample at $b = (\sqrt{3}, 1) \in \mathrm{int}\, C_1$, repaired
   minimizer `triangleOptimalVertex b = triangleSupportVertex (-b)` attaining
   $\inf_{u \in T} (a + \langle b, u \rangle)$, constancy on open cones, and discontinuity at `0`.
3. **Enclosing hyperbox $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$ and scaling $M = 5/2$**:
   `exampleRNeg`, `exampleRPos`, `exampleHyperbox`, corner convex hull, inclusion
   `triangleCVS ⊆ exampleHyperbox`, exact bound `hyperboxMaxGauge ... triangleGauge = 5 / 2`, and
   counterexamples for the unnegated orthant corner rule and unswapped asymmetric radius $r_2$.
4. **Planar nonlinear system, drift-typo counterexample, global CLF & SCP, and triangle GAS**:
   `exampleInputs`, refutation of `IsCLF` for `exampleDriftTypo` at $x = (10, 1)$, global CLF and
   SCP ratio limit $a(x)/\beta(x) \to 0$ for `exampleDrift`, closed-loop GAS on $H$, and
   end-to-end continuous stabilization on $T$ for $M = 5/2$ (and all $k \ge 5/2$) with high-gain
   convergence to $\partial T$.

## Main declarations

* `Papers.arxiv_2112_02451.triangleVertex0`..`triangleVertex2`, `triangleVertex`, `triangleCVS`,
  `triangleDualVec`, `triangleGauge`, `cvsSublevel_triangleGauge_eq`, `isCompact_triangleCVS`,
  `convex_triangleCVS`, `isGauge_triangleGauge`, `zero_mem_interior_triangleCVS`.
* `Papers.arxiv_2112_02451.triangleCone1`..`triangleCone3`, `triangleCone_union_eq_univ`,
  `triangleSupportVertex`, `inner_le_triangleSupportVertex`,
  `erratum_triangleCone_support_vs_min_counterexample`, `triangleOptimalVertex`,
  `sInf_triangleCVS_eq_inner_triangleOptimalVertex`, `not_continuousAt_triangleOptimalVertex_zero`.
* `Papers.arxiv_2112_02451.exampleRNeg`, `exampleRPos`, `exampleHyperbox`,
  `exampleHyperbox_eq_convexHull`, `triangleCVS_subset_exampleHyperbox`,
  `hyperboxMaxGauge_triangleGauge_eq`, `erratum_hyperbox_orthant_assignment_counterexample`,
  `erratum_unswapped_r2_fails_clf_inequality`.
* `Papers.arxiv_2112_02451.exampleInputs`, `exampleDriftTypo`,
  `erratum_exampleDriftTypo_not_isCLF`, `exampleDrift`, `isCLF_exampleDrift_exampleHyperbox`,
  `tendsto_exampleDrift_div_leyvaBetaR_zero`, `hasSCP_exampleDrift_exampleHyperbox`,
  `exampleHyperbox_globalAsymptoticallyStable`, `planarTriangle_globalAsymptoticallyStable`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.02451v2`):
- Section 4, lines 341–364, and Section 5,
  line 634: `triangleVertex0`..`2`, `triangleVertex`, `triangleCVS`, `triangleDualVec`,
  `triangleGauge`, `cvsSublevel_triangleGauge_eq`, `isCompact_triangleCVS`, `convex_triangleCVS`,
  `isGauge_triangleGauge`, `zero_mem_interior_triangleCVS`.
- Section 4, lines 365–400, and Section 2.2, line 176: `triangleCone1`..`3`,
  `triangleCone_union_eq_univ`, `triangleSupportVertex`, `inner_le_triangleSupportVertex`,
  `triangleOptimalVertex`, `sInf_triangleCVS_eq_inner_triangleOptimalVertex`,
  `not_continuousAt_triangleOptimalVertex_zero`.
- Section 4, lines 401–466 and 547–566: `exampleRNeg`, `exampleRPos`,
  `exampleHyperbox`, `hyperboxVertex1`..`4`, `exampleHyperbox_eq_convexHull`,
  `triangleCVS_subset_exampleHyperbox`, `hyperboxMaxGauge_triangleGauge_eq`.
- Section 4, lines 489–626: `exampleInputs`, `exampleDrift`,
  `driftLieDeriv_exampleDrift`, `isCLF_exampleDrift_exampleHyperbox`,
  `tendsto_exampleDrift_div_leyvaBetaR_zero`, `hasSCP_exampleDrift_exampleHyperbox`,
  `exampleHyperbox_globalAsymptoticallyStable`, `planarTriangle_globalAsymptoticallyStable`.

## Formalization Notes

In `arXiv:2112.02451v2`, Section 4:
- **Triangle cone vertex assignment (lines 385–396)**: assigning $\omega(b) = v_1$ on $C_1$, $v_2$
  on $C_2$, and $v_0 = (0, -2)$ on $C_3$ maximizes $\langle b, u \rangle$ over $T$ rather than
  minimizing it (`erratum_triangleCone_support_vs_min_counterexample`); evaluating at $-b$
  (`triangleOptimalVertex`) achieves $\min_{u \in T} (a + \langle b, u \rangle)$.
- **Hyperbox orthant assignment and asymmetric radius $r_2$ (lines 433–440, 458–462, 519–525,
  557–566)**: assigning $\overline{\omega}(b) = v_1 = (\sqrt{3}, 1)$ on
  $\mathrm{cl}(\mathbb{R}^2_{++})$ maximizes rather than minimizes $\langle b, u \rangle$ over $H$
  (`erratum_hyperbox_orthant_assignment_counterexample`), and the unswapped radius $r_2(x_2) = 1$
  ($x_2 \ge 0$), $2$ ($x_2 \le 0$) violates $a(x) - (\sqrt{3}|x_1| + r_2(x_2)|x_2|) < 0$ at
  $x = (1/10, 10)$ (`erratum_unswapped_r2_fails_clf_inequality`), whereas `leyvaBetaR` satisfies
  the global CLF inequality everywhere off $0$ (`isCLF_exampleDrift_exampleHyperbox`).
- **Second drift component numerator (line 494 vs. lines 513, 515, 541)**: line 494 prints
  $\frac{x_1^2}{1 + x_2^2}$ where lines 513, 515, and 541 expand $\dot{V}$ and $a(x)$ with
  $\frac{x_2^2}{1 + x_2^2}$; the line 494 formula fails `IsCLF` on both $H$ and $T$ at $x = (10, 1)$
  (`erratum_exampleDriftTypo_not_isCLF`).
-/

public section

namespace Papers.arxiv_2112_02451

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Planar Triangle Control Value Set $T$ and Polyhedral Gauge $\phi_T$ -/

/-- Bottom vertex $v_0 = (0, -2)$ of the planar triangle control value set. -/
noncomputable def triangleVertex0 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2]
/-- Definitional expansion of `triangleVertex0`. -/
theorem triangleVertex0_def : triangleVertex0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -2] := by rfl
@[simp, grind =]
theorem triangleVertex0_apply (i : Fin 2) : triangleVertex0 i = (![0, -2] : Fin 2 → ℝ) i := by rfl

/-- Upper-right vertex $v_1 = (\sqrt{3}, 1)$ of the planar triangle control value set. -/
noncomputable def triangleVertex1 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, 1]
/-- Definitional expansion of `triangleVertex1`. -/
theorem triangleVertex1_def :
    triangleVertex1 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, 1] := by rfl
@[simp, grind =]
theorem triangleVertex1_apply (i : Fin 2) :
    triangleVertex1 i = (![Real.sqrt 3, 1] : Fin 2 → ℝ) i := by rfl

/-- Upper-left vertex $v_2 = (-\sqrt{3}, 1)$ of the planar triangle control value set. -/
noncomputable def triangleVertex2 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, 1]
/-- Definitional expansion of `triangleVertex2`. -/
theorem triangleVertex2_def :
    triangleVertex2 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, 1] := by rfl
@[simp, grind =]
theorem triangleVertex2_apply (i : Fin 2) :
    triangleVertex2 i = (![-Real.sqrt 3, 1] : Fin 2 → ℝ) i := by rfl

/-- Indexed family `![v_0, v_1, v_2]` of the three vertices of the planar triangle CVS. -/
noncomputable def triangleVertex : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![triangleVertex0, triangleVertex1, triangleVertex2]
/-- Definitional expansion of `triangleVertex`. -/
theorem triangleVertex_def :
    triangleVertex = ![triangleVertex0, triangleVertex1, triangleVertex2] := by rfl
@[simp, grind =] theorem triangleVertex_zero : triangleVertex 0 = triangleVertex0 := by rfl
@[simp, grind =] theorem triangleVertex_one : triangleVertex 1 = triangleVertex1 := by rfl
@[simp, grind =] theorem triangleVertex_two : triangleVertex 2 = triangleVertex2 := by rfl

/-- Planar equilateral triangle control value set $T = \mathrm{conv}\{v_0, v_1, v_2\}$. -/
noncomputable def triangleCVS : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {triangleVertex0, triangleVertex1, triangleVertex2}
/-- Definitional expansion of `triangleCVS`. -/
theorem triangleCVS_def :
    triangleCVS = convexHull ℝ {triangleVertex0, triangleVertex1, triangleVertex2} := by rfl

/-- `triangleCVS` coincides with the convex hull of `Set.range triangleVertex`. -/
theorem triangleCVS_eq_convexHull_range :
    triangleCVS = convexHull ℝ (Set.range triangleVertex) := by
  rw [triangleCVS_def]; congr 1; ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- Every indexed vertex `triangleVertex i` belongs to `triangleCVS`. -/
theorem triangleVertex_mem_triangleCVS (i : Fin 3) : triangleVertex i ∈ triangleCVS := by
  rw [triangleCVS_eq_convexHull_range]; exact subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Dual facet normal vectors $(0, 1)$, $(\frac{\sqrt{3}}{2}, -\frac{1}{2})$, and
$(-\frac{\sqrt{3}}{2}, -\frac{1}{2})$ defining the half-space representation of `triangleCVS`. -/
noncomputable def triangleDualVec : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3 / 2, -1 / 2],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3 / 2, -1 / 2]]
/-- Definitional expansion of `triangleDualVec`. -/
theorem triangleDualVec_def :
    triangleDualVec =
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3 / 2, -1 / 2],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3 / 2, -1 / 2]] := by rfl
@[simp, grind =]
theorem triangleDualVec_zero_apply (j : Fin 2) :
    triangleDualVec 0 j = (![0, 1] : Fin 2 → ℝ) j := by rfl
@[simp, grind =]
theorem triangleDualVec_one_apply (j : Fin 2) :
    triangleDualVec 1 j = (![Real.sqrt 3 / 2, -1 / 2] : Fin 2 → ℝ) j := by rfl
@[simp, grind =]
theorem triangleDualVec_two_apply (j : Fin 2) :
    triangleDualVec 2 j = (![-Real.sqrt 3 / 2, -1 / 2] : Fin 2 → ℝ) j := by rfl

/-- Piecewise-linear polyhedral gauge $\phi_T(u) = \max_{i \in \{0,1,2\}} \langle d_i, u \rangle$
of the planar triangle `triangleCVS`. -/
noncomputable def triangleGauge : EuclideanSpace ℝ (Fin 2) → ℝ := polyhedralMaxFun triangleDualVec
/-- Definitional expansion of `triangleGauge`. -/
theorem triangleGauge_def : triangleGauge = polyhedralMaxFun triangleDualVec := by rfl
@[grind =]
theorem triangleGauge_apply (u : EuclideanSpace ℝ (Fin 2)) :
    triangleGauge u = polyhedralMaxFun triangleDualVec u := by rfl

private lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_three_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma one_lt_sqrt_three : 1 < Real.sqrt 3 := by
  simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)

private lemma inner_triangleDualVec (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪triangleDualVec 0, u⟫ = u 1 ∧
      ⟪triangleDualVec 1, u⟫ = Real.sqrt 3 / 2 * u 0 - 1 / 2 * u 1 ∧
      ⟪triangleDualVec 2, u⟫ = -(Real.sqrt 3 / 2) * u 0 - 1 / 2 * u 1 := by
  refine ⟨by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [triangleDualVec_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; ring
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [triangleDualVec_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; ring

/-- Explicit three-facet inequality characterization of `triangleGauge u ≤ c`. -/
theorem triangleGauge_le_iff {u : EuclideanSpace ℝ (Fin 2)} {c : ℝ} :
    triangleGauge u ≤ c ↔ u 1 ≤ c ∧ Real.sqrt 3 / 2 * u 0 - 1 / 2 * u 1 ≤ c ∧
      -(Real.sqrt 3 / 2) * u 0 - 1 / 2 * u 1 ≤ c := by
  obtain ⟨hd0, hd1, hd2⟩ := inner_triangleDualVec u
  rw [triangleGauge_apply, polyhedralMaxFun_le_iff]
  refine ⟨fun h ↦ ⟨hd0 ▸ h 0, hd1 ▸ h 1, hd2 ▸ h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · simpa [Fin.zero_eta, hd0] using h0
  · simpa [Fin.mk_one, hd1] using h1
  · simpa [Fin.reduceFinMk, hd2] using h2

private lemma exists_pos_inner_triangleDualVec {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    ∃ i : Fin 3, 0 < ⟪triangleDualVec i, u⟫ := by
  by_contra hall; push Not at hall
  obtain ⟨hd0, hd1, hd2⟩ := inner_triangleDualVec u
  have h0 : u 1 ≤ 0 := hd0 ▸ hall 0
  have h1 : Real.sqrt 3 / 2 * u 0 - 1 / 2 * u 1 ≤ 0 := hd1 ▸ hall 1
  have h2 : -(Real.sqrt 3 / 2) * u 0 - 1 / 2 * u 1 ≤ 0 := hd2 ▸ hall 2
  have hu1 : u 1 = 0 := by linarith
  have hu0 : u 0 = 0 := (mul_eq_zero.mp (by linarith : Real.sqrt 3 * u 0 = 0)).resolve_left
    sqrt_three_pos.ne'
  exact hu (by ext j; fin_cases j <;> simp [hu0, hu1])

/-- `triangleGauge` is a convex positively homogeneous gauge on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isGauge_triangleGauge : Convex.IsGauge triangleGauge := by
  rw [triangleGauge_def]
  exact isGauge_polyhedralMaxFun fun _ hu ↦ exists_pos_inner_triangleDualVec hu

/-- The unit sublevel set of `triangleGauge` coincides exactly with `triangleCVS`. -/
theorem cvsSublevel_triangleGauge_eq : cvsSublevel triangleGauge = triangleCVS := by
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · rw [mem_cvsSublevel_iff, triangleGauge_le_iff] at hu
    obtain ⟨h0, h1, h2⟩ := hu
    let w : Fin 3 → ℝ
      | 0 => (1 - u 1) / 3
      | 1 => (2 + u 1 + Real.sqrt 3 * u 0) / 6
      | 2 => (2 + u 1 - Real.sqrt 3 * u 0) / 6
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w] <;> linarith
    have hw_sum : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; dsimp only [w]; ring
    have hcomb := (convex_convexHull ℝ {triangleVertex0, triangleVertex1, triangleVertex2}).sum_mem
      hw_nn hw_sum (fun i _ ↦ triangleVertex_mem_triangleCVS i)
    have hcomb_eq : ∑ i : Fin 3, w i • triangleVertex i = u := by
      ext j; rw [Fin.sum_univ_three]; fin_cases j
      · simp only [w, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          triangleVertex_zero, triangleVertex_one, triangleVertex_two, triangleVertex0_apply,
          triangleVertex1_apply, triangleVertex2_apply, Matrix.cons_val_zero]
        calc
          (1 - u 1) / 3 * 0 + (2 + u 1 + Real.sqrt 3 * u 0) / 6 * Real.sqrt 3 +
              (2 + u 1 - Real.sqrt 3 * u 0) / 6 * -Real.sqrt 3
            = (Real.sqrt 3 * Real.sqrt 3) * u 0 / 3 := by ring
          _ = u 0 := by rw [sqrt_three_mul_self]; ring
      · simp only [w, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          triangleVertex_zero, triangleVertex_one, triangleVertex_two, triangleVertex0_apply,
          triangleVertex1_apply, triangleVertex2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    rwa [hcomb_eq] at hcomb
  · rw [triangleCVS_def]
    refine convexHull_min ?_ (convex_cvsSublevel isGauge_triangleGauge)
    rintro u (rfl | rfl | rfl) <;> rw [mem_cvsSublevel_iff, triangleGauge_le_iff] <;>
      simp only [triangleVertex0_apply, triangleVertex1_apply, triangleVertex2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨by norm_num, by nlinarith [sqrt_three_mul_self], by nlinarith [sqrt_three_mul_self]⟩

/-- The planar triangle control value set `triangleCVS` is convex. -/
theorem convex_triangleCVS : Convex ℝ triangleCVS := convex_convexHull ℝ _
/-- The planar triangle control value set `triangleCVS` is compact. -/
theorem isCompact_triangleCVS : IsCompact triangleCVS := by
  rw [← cvsSublevel_triangleGauge_eq, triangleGauge_def, isCompact_cvsSublevel_polyhedralMaxFun_iff]
  exact fun _ hu ↦ exists_pos_inner_triangleDualVec hu
/-- The origin belongs to the topological interior of `triangleCVS`. -/
theorem zero_mem_interior_triangleCVS : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior triangleCVS := by
  rw [← cvsSublevel_triangleGauge_eq]; exact zero_mem_interior_cvsSublevel isGauge_triangleGauge

/-! ### 2. Polytopal Cones $C_1, C_2, C_3$, Support vs. Minimizing Vertex, and Discontinuity -/

/-- Closed polytopal cone
$C_1 = \{b \in \mathbb{R}^2 \mid b_0 \ge 0,\; -b_0 / \sqrt{3} \le b_1\}$. -/
def triangleCone1 : Set (EuclideanSpace ℝ (Fin 2)) := {b | 0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1}
/-- Definitional expansion of `triangleCone1`. -/
theorem triangleCone1_def : triangleCone1 = {b | 0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1} := by rfl
@[simp, grind =]
theorem mem_triangleCone1_iff {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ triangleCone1 ↔ 0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1 := by exact Iff.rfl

/-- Closed polytopal cone
$C_2 = \{b \in \mathbb{R}^2 \mid b_0 \le 0,\; b_0 / \sqrt{3} \le b_1\}$. -/
def triangleCone2 : Set (EuclideanSpace ℝ (Fin 2)) := {b | b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1}
/-- Definitional expansion of `triangleCone2`. -/
theorem triangleCone2_def : triangleCone2 = {b | b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1} := by rfl
@[simp, grind =]
theorem mem_triangleCone2_iff {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ triangleCone2 ↔ b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1 := by exact Iff.rfl

/-- Closed polytopal cone
$C_3 = \{b \in \mathbb{R}^2 \mid b_1 \le 0,\; \sqrt{3} b_1 \le b_0 \le -\sqrt{3} b_1\}$. -/
def triangleCone3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {b | b 1 ≤ 0 ∧ Real.sqrt 3 * b 1 ≤ b 0 ∧ b 0 ≤ -Real.sqrt 3 * b 1}
/-- Definitional expansion of `triangleCone3`. -/
theorem triangleCone3_def :
    triangleCone3 = {b | b 1 ≤ 0 ∧ Real.sqrt 3 * b 1 ≤ b 0 ∧ b 0 ≤ -Real.sqrt 3 * b 1} := by rfl
@[simp, grind =]
theorem mem_triangleCone3_iff {b : EuclideanSpace ℝ (Fin 2)} :
    b ∈ triangleCone3 ↔ b 1 ≤ 0 ∧ Real.sqrt 3 * b 1 ≤ b 0 ∧ b 0 ≤ -Real.sqrt 3 * b 1 := by
  exact Iff.rfl

/-- The three polytopal cones `triangleCone1`, `triangleCone2`, and `triangleCone3` cover
`EuclideanSpace ℝ (Fin 2)`. -/
theorem triangleCone_union_eq_univ :
    triangleCone1 ∪ triangleCone2 ∪ triangleCone3 = Set.univ := by
  ext b; simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  rcases le_or_gt 0 (b 0) with hb0 | hb0
  · rcases le_or_gt (-b 0 / Real.sqrt 3) (b 1) with hb1 | hb1
    · exact Or.inl (Or.inl ⟨hb0, hb1⟩)
    · have hb1_neg : b 1 < 0 :=
        hb1.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb0) hs3.le)
      have hmul : b 1 * Real.sqrt 3 < -b 0 := (lt_div_iff₀ hs3).mp hb1
      exact Or.inr ⟨hb1_neg.le, by nlinarith, by linarith⟩
  · rcases le_or_gt (b 0 / Real.sqrt 3) (b 1) with hb1 | hb1
    · exact Or.inl (Or.inr ⟨hb0.le, hb1⟩)
    · have hb1_neg : b 1 < 0 := hb1.trans (div_neg_of_neg_of_pos hb0 hs3)
      have hmul : b 1 * Real.sqrt 3 < b 0 := (lt_div_iff₀ hs3).mp hb1
      exact Or.inr ⟨hb1_neg.le, by linarith, by nlinarith⟩

private lemma add_smul_single_mem_ball (b : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε)
    (i : Fin 2) (s : ℝ) (hs : |s| = ε / 2) :
    b + s • EuclideanSpace.single i (1 : ℝ) ∈ ball b ε := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs,
    PiLp.norm_single, norm_one, mul_one]
  exact half_lt_self hε

private lemma add_smul_single_zero_apply (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (b + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = b 0 + s ∧
      (b + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = b 1 := by simp

private lemma add_smul_single_one_apply (b : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    (b + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = b 0 ∧
      (b + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = b 1 + s := by simp

private lemma interior_triangleCone1_eq :
    interior triangleCone1 = {b | 0 < b 0 ∧ -b 0 / Real.sqrt 3 < b 1} := by
  have hb0 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 0) := PiLp.continuous_apply 2 _ 0
  have hb1 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 1) := PiLp.continuous_apply 2 _ 1
  refine Subset.antisymm (fun b hb ↦ ?_) (interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt continuous_const hb0).inter (isOpen_lt (hb0.neg.div_const _) hb1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  have habs : |-(ε / 2)| = ε / 2 := by rw [abs_neg, abs_of_pos (half_pos hε)]
  have hz₀ := (hball (add_smul_single_mem_ball b hε 0 (-(ε / 2)) habs)).1
  have hz₁ := (hball (add_smul_single_mem_ball b hε 1 (-(ε / 2)) habs)).2
  rw [(add_smul_single_zero_apply b _).1] at hz₀
  rw [(add_smul_single_one_apply b _).1, (add_smul_single_one_apply b _).2] at hz₁
  exact ⟨by linarith, by linarith⟩

private lemma interior_triangleCone2_eq :
    interior triangleCone2 = {b | b 0 < 0 ∧ b 0 / Real.sqrt 3 < b 1} := by
  have hb0 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 0) := PiLp.continuous_apply 2 _ 0
  have hb1 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 1) := PiLp.continuous_apply 2 _ 1
  refine Subset.antisymm (fun b hb ↦ ?_) (interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt hb0 continuous_const).inter (isOpen_lt (hb0.div_const _) hb1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  have hpos : |ε / 2| = ε / 2 := abs_of_pos (half_pos hε)
  have hneg : |-(ε / 2)| = ε / 2 := by rw [abs_neg, hpos]
  have hz₀ := (hball (add_smul_single_mem_ball b hε 0 (ε / 2) hpos)).1
  have hz₁ := (hball (add_smul_single_mem_ball b hε 1 (-(ε / 2)) hneg)).2
  rw [(add_smul_single_zero_apply b _).1] at hz₀
  rw [(add_smul_single_one_apply b _).1, (add_smul_single_one_apply b _).2] at hz₁
  exact ⟨by linarith, by linarith⟩

private lemma interior_triangleCone3_eq :
    interior triangleCone3 =
      {b | b 1 < 0 ∧ Real.sqrt 3 * b 1 < b 0 ∧ b 0 < -Real.sqrt 3 * b 1} := by
  have hb0 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 0) := PiLp.continuous_apply 2 _ 0
  have hb1 : Continuous (fun b : EuclideanSpace ℝ (Fin 2) ↦ b 1) := PiLp.continuous_apply 2 _ 1
  refine Subset.antisymm (fun b hb ↦ ?_) (interior_maximal
    (fun _ h ↦ ⟨h.1.le, h.2.1.le, h.2.2.le⟩) <| (isOpen_lt hb1 continuous_const).inter <|
      (isOpen_lt (continuous_const.mul hb1) hb0).inter (isOpen_lt hb0 (continuous_const.mul hb1)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  have hpos : |ε / 2| = ε / 2 := abs_of_pos (half_pos hε)
  have hneg : |-(ε / 2)| = ε / 2 := by rw [abs_neg, hpos]
  have hz₁ := (hball (add_smul_single_mem_ball b hε 1 (ε / 2) hpos)).1
  have hz_lo := (hball (add_smul_single_mem_ball b hε 0 (-(ε / 2)) hneg)).2.1
  have hz_hi := (hball (add_smul_single_mem_ball b hε 0 (ε / 2) hpos)).2.2
  rw [(add_smul_single_one_apply b _).2] at hz₁
  rw [(add_smul_single_zero_apply b _).1, (add_smul_single_zero_apply b _).2] at hz_lo hz_hi
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Support-maximizing vertex selector assigning `triangleVertex1` on `triangleCone1`,
`triangleVertex2` on `triangleCone2 \ triangleCone1`, and `triangleVertex0` otherwise. -/
noncomputable def triangleSupportVertex (b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1 then triangleVertex1
  else if b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1 then triangleVertex2
  else triangleVertex0
/-- Definitional expansion of `triangleSupportVertex`. -/
theorem triangleSupportVertex_def (b : EuclideanSpace ℝ (Fin 2)) :
    triangleSupportVertex b =
      if 0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1 then triangleVertex1
      else if b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1 then triangleVertex2
      else triangleVertex0 := by rfl

private lemma triangleSupportVertex_mem_vertices (b : EuclideanSpace ℝ (Fin 2)) :
    triangleSupportVertex b ∈
      ({triangleVertex0, triangleVertex1, triangleVertex2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [triangleSupportVertex_def]; split_ifs <;> simp

private lemma inner_triangleVertex_eq (b : EuclideanSpace ℝ (Fin 2)) :
    ⟪b, triangleVertex0⟫ = -2 * b 1 ∧ ⟪b, triangleVertex1⟫ = Real.sqrt 3 * b 0 + b 1 ∧
      ⟪b, triangleVertex2⟫ = -Real.sqrt 3 * b 0 + b 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [PiLp.inner_apply, Fin.sum_univ_two] <;>
    simp only [triangleVertex0_apply, triangleVertex1_apply, triangleVertex2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;> ring

/-- `triangleSupportVertex b` maximizes the linear functional `u ↦ ⟪b, u⟫` over `triangleCVS`. -/
theorem inner_le_triangleSupportVertex (b : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ triangleCVS) :
    ⟪b, u⟫ ≤ ⟪b, triangleSupportVertex b⟫ := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  obtain ⟨hv0, hv1, hv2⟩ := inner_triangleVertex_eq b
  have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | ⟪b, v⟫ ≤ ⟪b, triangleSupportVertex b⟫} := by
    intro x hx y hy c d hc hd hcd
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      c * ⟪b, x⟫ + d * ⟪b, y⟫
          ≤ c * ⟪b, triangleSupportVertex b⟫ + d * ⟪b, triangleSupportVertex b⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
      _ = ⟪b, triangleSupportVertex b⟫ := by linear_combination ⟪b, triangleSupportVertex b⟫ * hcd
  have hc3_of_not : ∀ (h1 : ¬(0 ≤ b 0 ∧ -b 0 / Real.sqrt 3 ≤ b 1))
      (h2 : ¬(b 0 ≤ 0 ∧ b 0 / Real.sqrt 3 ≤ b 1)), b ∈ triangleCone3 := fun h1 h2 ↦ by
    have hall : b ∈ triangleCone1 ∪ triangleCone2 ∪ triangleCone3 := by
      rw [triangleCone_union_eq_univ]; trivial
    rcases hall with (hc1 | hc2) | hc3
    · exact False.elim (h1 hc1)
    · exact False.elim (h2 hc2)
    · exact hc3
  refine convexHull_min (fun v hv ↦ ?_) hconv hu
  rcases hv with rfl | rfl | rfl <;> rw [Set.mem_ofPred_eq, triangleSupportVertex_def]
  · split_ifs with h1 h2
    · have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs3).mp h1.2) hs3.le
      rw [mul_assoc, sqrt_three_mul_self] at hm; rw [hv0, hv1]; linarith
    · have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hs3).mp h2.2) hs3.le
      rw [mul_assoc, sqrt_three_mul_self] at hm; rw [hv0, hv2]; linarith
    · exact le_rfl
  · split_ifs with h1 h2
    · exact le_rfl
    · rw [hv1, hv2]; nlinarith [h2.1, hs3]
    · obtain ⟨_, _, hb_hi⟩ := hc3_of_not h1 h2
      have hm := mul_le_mul_of_nonneg_left hb_hi hs3.le
      rw [hv1, hv0]; nlinarith [sqrt_three_mul_self]
  · split_ifs with h1 h2
    · rw [hv2, hv1]; nlinarith [h1.1, hs3]
    · exact le_rfl
    · obtain ⟨_, hb_lo, _⟩ := hc3_of_not h1 h2
      have hm := mul_le_mul_of_nonneg_left hb_lo hs3.le
      rw [hv2, hv0]; nlinarith [sqrt_three_mul_self]

/-- Counterexample at $b = (\sqrt{3}, 1)$: $b$ lies strictly inside `interior triangleCone1` (and
outside `triangleCone2` and `triangleCone3`), yet `triangleSupportVertex b = triangleVertex1`
yields $\langle b, v_1 \rangle = 4$ while $v_0 \in T$ achieves $\langle b, v_0 \rangle = -2 < 4$. -/
theorem erratum_triangleCone_support_vs_min_counterexample :
    let b := triangleVertex1
    b ∈ interior triangleCone1 ∧ b ∉ triangleCone2 ∧ b ∉ triangleCone3 ∧
    triangleSupportVertex b = triangleVertex1 ∧ ⟪b, triangleSupportVertex b⟫ = 4 ∧
    triangleVertex0 ∈ triangleCVS ∧ ⟪b, triangleVertex0⟫ = -2 ∧
    ⟪b, triangleVertex0⟫ < ⟪b, triangleSupportVertex b⟫ := by
  intro b
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have hb_int : b ∈ interior triangleCone1 := by
    rw [interior_triangleCone1_eq, Set.mem_ofPred_eq]
    simp only [b, triangleVertex1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hs3, by rw [neg_div, div_self hs3.ne']; norm_num⟩
  have hb_not2 : b ∉ triangleCone2 := fun h ↦ by
    linarith [show Real.sqrt 3 ≤ 0 by simpa [b] using h.1]
  have hb_not3 : b ∉ triangleCone3 := fun h ↦ by
    linarith [show (1 : ℝ) ≤ 0 by simpa [b] using h.1]
  have hsup : triangleSupportVertex b = triangleVertex1 := by
    rw [triangleSupportVertex_def]
    exact ite_eq_left_iff.mpr fun h ↦ (h (interior_subset hb_int)).elim
  obtain ⟨hv0, hv1, _⟩ := inner_triangleVertex_eq b
  have hinner1 : ⟪b, triangleSupportVertex b⟫ = 4 := by
    rw [hsup, hv1]
    simp only [b, triangleVertex1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sqrt_three_mul_self]
  have hinner0 : ⟪b, triangleVertex0⟫ = -2 := by rw [hv0]; simp [b]
  exact ⟨hb_int, hb_not2, hb_not3, hsup, hinner1, triangleVertex_mem_triangleCVS 0, hinner0,
    by linarith⟩

/-- Repaired optimal vertex selector `triangleOptimalVertex b = triangleSupportVertex (-b)`
minimizing `u ↦ ⟪b, u⟫` over `triangleCVS`. -/
noncomputable def triangleOptimalVertex (b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := triangleSupportVertex (-b)
/-- Definitional expansion of `triangleOptimalVertex`. -/
theorem triangleOptimalVertex_def (b : EuclideanSpace ℝ (Fin 2)) :
    triangleOptimalVertex b = triangleSupportVertex (-b) := by rfl
/-- `triangleOptimalVertex b` always takes values in the three vertices of `triangleCVS`. -/
theorem triangleOptimalVertex_mem_vertices (b : EuclideanSpace ℝ (Fin 2)) :
    triangleOptimalVertex b ∈
      ({triangleVertex0, triangleVertex1, triangleVertex2} : Set (EuclideanSpace ℝ (Fin 2))) :=
  triangleSupportVertex_mem_vertices (-b)
/-- `triangleOptimalVertex b` belongs to `triangleCVS` for every `b`. -/
theorem triangleOptimalVertex_mem_triangleCVS (b : EuclideanSpace ℝ (Fin 2)) :
    triangleOptimalVertex b ∈ triangleCVS :=
  subset_convexHull ℝ _ (triangleOptimalVertex_mem_vertices b)
/-- `triangleOptimalVertex b` minimizes `u ↦ ⟪b, u⟫` over `triangleCVS`. -/
theorem inner_triangleOptimalVertex_le (b : EuclideanSpace ℝ (Fin 2))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ triangleCVS) :
    ⟪b, triangleOptimalVertex b⟫ ≤ ⟪b, u⟫ := by
  have h := inner_le_triangleSupportVertex (-b) hu
  rw [inner_neg_left, inner_neg_left, ← triangleOptimalVertex_def] at h; linarith

/-- Exact CLF linear-program infimum over the planar triangle:
$\inf_{u \in T} (a + \langle b, u \rangle) = a + \langle b, \mathrm{triangleOptimalVertex}(b)
\rangle$. -/
theorem sInf_triangleCVS_eq_inner_triangleOptimalVertex (a : ℝ) (b : EuclideanSpace ℝ (Fin 2)) :
    sInf ((fun u ↦ a + ⟪b, u⟫) '' triangleCVS) = a + ⟪b, triangleOptimalVertex b⟫ := by
  have hmem := triangleOptimalVertex_mem_triangleCVS b
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, mem_image_of_mem _ hmem⟩ ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩; linarith [inner_triangleOptimalVertex_le b hu]
  · exact fun _ hw ↦ ⟨_, mem_image_of_mem _ hmem, hw⟩

/-- On `{b | -b ∈ interior triangleCone1}`, `triangleOptimalVertex` equals `triangleVertex1`. -/
theorem triangleOptimalVertex_eq_of_neg_mem_interior_cone1
    {b : EuclideanSpace ℝ (Fin 2)} (hb : -b ∈ interior triangleCone1) :
    triangleOptimalVertex b = triangleVertex1 := by
  rw [triangleOptimalVertex_def, triangleSupportVertex_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h (interior_subset hb)).elim

/-- On `{b | -b ∈ interior triangleCone2}`, `triangleOptimalVertex` equals `triangleVertex2`. -/
theorem triangleOptimalVertex_eq_of_neg_mem_interior_cone2
    {b : EuclideanSpace ℝ (Fin 2)} (hb : -b ∈ interior triangleCone2) :
    triangleOptimalVertex b = triangleVertex2 := by
  rw [interior_triangleCone2_eq, Set.mem_ofPred_eq] at hb
  rw [triangleOptimalVertex_def, triangleSupportVertex_def,
    ite_eq_right_iff.mpr fun h1 ↦ by linarith [h1.1, hb.1]]
  exact ite_eq_left_iff.mpr fun h2 ↦ (h2 ⟨hb.1.le, hb.2.le⟩).elim

/-- On `{b | -b ∈ interior triangleCone3}`, `triangleOptimalVertex` equals `triangleVertex0`. -/
theorem triangleOptimalVertex_eq_of_neg_mem_interior_cone3
    {b : EuclideanSpace ℝ (Fin 2)} (hb : -b ∈ interior triangleCone3) :
    triangleOptimalVertex b = triangleVertex0 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  rw [interior_triangleCone3_eq, Set.mem_ofPred_eq] at hb
  have hnot1 : ¬ (0 ≤ (-b) 0 ∧ -(-b) 0 / Real.sqrt 3 ≤ (-b) 1) := fun ⟨_, hle⟩ ↦ by
    linarith [(div_le_iff₀ hs3).mp hle, hb.2.2]
  have hnot2 : ¬ ((-b) 0 ≤ 0 ∧ (-b) 0 / Real.sqrt 3 ≤ (-b) 1) := fun ⟨_, hle⟩ ↦ by
    linarith [(div_le_iff₀ hs3).mp hle, hb.2.1]
  rw [triangleOptimalVertex_def, triangleSupportVertex_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim, ite_eq_right_iff.mpr fun h ↦ (hnot2 h).elim]

/-- The vertex-valued optimal control selector `triangleOptimalVertex` is discontinuous at `0`. -/
theorem not_continuousAt_triangleOptimalVertex_zero : ¬ ContinuousAt triangleOptimalVertex 0 := by
  intro hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let b : EuclideanSpace ℝ (Fin 2) := (δ / 2) • EuclideanSpace.single 1 (1 : ℝ)
  have hb_dist : dist b 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, PiLp.norm_single,
      norm_one, mul_one]; exact half_lt_self hδ
  have hb_int3 : -b ∈ interior triangleCone3 := by
    rw [interior_triangleCone3_eq, Set.mem_ofPred_eq]
    rw [show (-b) 0 = 0 by simp [b], show (-b) 1 = -(δ / 2) by simp [b]]
    exact ⟨by linarith, by nlinarith [sqrt_three_pos], by nlinarith [sqrt_three_pos]⟩
  have hval_b := triangleOptimalVertex_eq_of_neg_mem_interior_cone3 hb_int3
  have hval_0 : triangleOptimalVertex 0 = triangleVertex1 := by
    rw [triangleOptimalVertex_def, neg_zero, triangleSupportVertex_def]; simp
  have hlt : ‖triangleVertex0 - triangleVertex1‖ < 1 := by
    simpa [dist_eq_norm, hval_b, hval_0] using hball hb_dist
  have hcoord : |(triangleVertex0 - triangleVertex1) 1| ≤ ‖triangleVertex0 - triangleVertex1‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (triangleVertex0 - triangleVertex1) 1
  have h3 : |(triangleVertex0 - triangleVertex1) 1| = 3 := by
    simp only [PiLp.sub_apply, triangleVertex0_apply, triangleVertex1_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  linarith

/-! ### 3. Enclosing Hyperbox $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$, Scaling $M = 5/2$, and
Discrepancy Counterexamples -/

/-- Negative semi-radii `![√3, 2]` of $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$. -/
noncomputable def exampleRNeg : Fin 2 → ℝ := ![Real.sqrt 3, 2]
/-- Definitional expansion of `exampleRNeg`. -/
theorem exampleRNeg_def : exampleRNeg = ![Real.sqrt 3, 2] := by rfl
@[simp, grind =] theorem exampleRNeg_zero : exampleRNeg 0 = Real.sqrt 3 := by rfl
@[simp, grind =] theorem exampleRNeg_one : exampleRNeg 1 = 2 := by rfl
/-- Both coordinates of `exampleRNeg` are strictly positive. -/
theorem exampleRNeg_pos (i : Fin 2) : 0 < exampleRNeg i := by
  fin_cases i <;> [exact sqrt_three_pos; norm_num]

/-- Positive semi-radii `![√3, 1]` of $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$. -/
noncomputable def exampleRPos : Fin 2 → ℝ := ![Real.sqrt 3, 1]
/-- Definitional expansion of `exampleRPos`. -/
theorem exampleRPos_def : exampleRPos = ![Real.sqrt 3, 1] := by rfl
@[simp, grind =] theorem exampleRPos_zero : exampleRPos 0 = Real.sqrt 3 := by rfl
@[simp, grind =] theorem exampleRPos_one : exampleRPos 1 = 1 := by rfl
/-- Both coordinates of `exampleRPos` are strictly positive. -/
theorem exampleRPos_pos (i : Fin 2) : 0 < exampleRPos i := by
  fin_cases i <;> [exact sqrt_three_pos; norm_num]

/-- Enclosing asymmetric planar hyperbox $H = [-\sqrt{3}, \sqrt{3}] \times [-2, 1]$. -/
noncomputable def exampleHyperbox : Set (EuclideanSpace ℝ (Fin 2)) :=
  hyperbox exampleRNeg exampleRPos
/-- Definitional expansion of `exampleHyperbox`. -/
theorem exampleHyperbox_def : exampleHyperbox = hyperbox exampleRNeg exampleRPos := by rfl
@[simp, grind =] theorem mem_exampleHyperbox_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ exampleHyperbox ↔
      (-Real.sqrt 3 ≤ u 0 ∧ u 0 ≤ Real.sqrt 3) ∧ (-2 ≤ u 1 ∧ u 1 ≤ 1) := by
  rw [exampleHyperbox_def, mem_hyperbox_iff, Fin.forall_fin_two]; simp

/-- Upper-right corner $(\sqrt{3}, 1)$ of `exampleHyperbox`. -/
noncomputable def hyperboxVertex1 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, 1]
/-- Definitional expansion of `hyperboxVertex1`. -/
theorem hyperboxVertex1_def :
    hyperboxVertex1 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, 1] := by rfl
@[simp, grind =] theorem hyperboxVertex1_apply (i : Fin 2) :
    hyperboxVertex1 i = (![Real.sqrt 3, 1] : Fin 2 → ℝ) i := by rfl

/-- Upper-left corner $(-\sqrt{3}, 1)$ of `exampleHyperbox`. -/
noncomputable def hyperboxVertex2 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, 1]
/-- Definitional expansion of `hyperboxVertex2`. -/
theorem hyperboxVertex2_def :
    hyperboxVertex2 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, 1] := by rfl
@[simp, grind =] theorem hyperboxVertex2_apply (i : Fin 2) :
    hyperboxVertex2 i = (![-Real.sqrt 3, 1] : Fin 2 → ℝ) i := by rfl

/-- Lower-left corner $(-\sqrt{3}, -2)$ of `exampleHyperbox`. -/
noncomputable def hyperboxVertex3 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, -2]
/-- Definitional expansion of `hyperboxVertex3`. -/
theorem hyperboxVertex3_def :
    hyperboxVertex3 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sqrt 3, -2] := by rfl
@[simp, grind =] theorem hyperboxVertex3_apply (i : Fin 2) :
    hyperboxVertex3 i = (![-Real.sqrt 3, -2] : Fin 2 → ℝ) i := by rfl

/-- Lower-right corner $(\sqrt{3}, -2)$ of `exampleHyperbox`. -/
noncomputable def hyperboxVertex4 : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, -2]
/-- Definitional expansion of `hyperboxVertex4`. -/
theorem hyperboxVertex4_def :
    hyperboxVertex4 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.sqrt 3, -2] := by rfl
@[simp, grind =] theorem hyperboxVertex4_apply (i : Fin 2) :
    hyperboxVertex4 i = (![Real.sqrt 3, -2] : Fin 2 → ℝ) i := by rfl

/-- `exampleHyperbox` equals the convex hull of its four corners. -/
theorem exampleHyperbox_eq_convexHull :
    exampleHyperbox =
      convexHull ℝ {hyperboxVertex1, hyperboxVertex2, hyperboxVertex3, hyperboxVertex4} := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {hyperboxVertex1, hyperboxVertex2, hyperboxVertex3, hyperboxVertex4}
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  refine Subset.antisymm (fun u hu ↦ ?_) ?_
  · rw [mem_exampleHyperbox_iff] at hu
    let α : ℝ := (u 0 + Real.sqrt 3) / (2 * Real.sqrt 3)
    let β : ℝ := (u 1 + 2) / 3
    have hα0 : 0 ≤ α := div_nonneg (by linarith [hu.1.1]) (by positivity)
    have hα_le : α ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hu.1.2])
    have hα1 : 0 ≤ 1 - α := by linarith
    have hβ0 : 0 ≤ β := div_nonneg (by linarith [hu.2.1]) (by norm_num)
    have hβ1 : 0 ≤ 1 - β := by linarith [hu.2.2, show β = (u 1 + 2) / 3 from rfl]
    let u_top : EuclideanSpace ℝ (Fin 2) := α • hyperboxVertex1 + (1 - α) • hyperboxVertex2
    let u_bot : EuclideanSpace ℝ (Fin 2) := α • hyperboxVertex4 + (1 - α) • hyperboxVertex3
    have hcomb : β • u_top + (1 - β) • u_bot ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S)
        ((convex_convexHull ℝ S) (subset_convexHull ℝ S (by simp [S]))
          (subset_convexHull ℝ S (by simp [S])) hα0 hα1 (by ring))
        ((convex_convexHull ℝ S) (subset_convexHull ℝ S (by simp [S]))
          (subset_convexHull ℝ S (by simp [S])) hα0 hα1 (by ring)) hβ0 hβ1 (by ring)
    have heq : β • u_top + (1 - β) • u_bot = u := by
      ext j; fin_cases j
      · simp only [u_top, u_bot, α, β, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hyperboxVertex1_apply, hyperboxVertex2_apply, hyperboxVertex3_apply,
          hyperboxVertex4_apply, Matrix.cons_val_zero]; field_simp [hs3.ne']; ring
      · simp only [u_top, u_bot, α, β, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hyperboxVertex1_apply, hyperboxVertex2_apply, hyperboxVertex3_apply,
          hyperboxVertex4_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    rwa [heq] at hcomb
  · rw [exampleHyperbox_def]
    refine convexHull_min ?_ (convex_hyperbox exampleRNeg exampleRPos)
    rintro v (rfl | rfl | rfl | rfl) <;> rw [← exampleHyperbox_def, mem_exampleHyperbox_iff] <;>
      simp only [hyperboxVertex1_apply, hyperboxVertex2_apply, hyperboxVertex3_apply,
        hyperboxVertex4_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The planar triangle `triangleCVS` is contained in `exampleHyperbox`. -/
theorem triangleCVS_subset_exampleHyperbox : triangleCVS ⊆ exampleHyperbox := by
  rw [triangleCVS_def, exampleHyperbox_def]
  refine convexHull_min ?_ (convex_hyperbox exampleRNeg exampleRPos)
  rintro v (rfl | rfl | rfl) <;> rw [← exampleHyperbox_def, mem_exampleHyperbox_iff] <;>
    simp only [triangleVertex0_apply, triangleVertex1_apply, triangleVertex2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    exact ⟨⟨by linarith [sqrt_three_pos], by linarith [sqrt_three_pos]⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Exact radial normalization scaling factor $M = \max_{u \in H} \phi_T(u) = 5 / 2$. -/
theorem hyperboxMaxGauge_triangleGauge_eq :
    hyperboxMaxGauge exampleRNeg exampleRPos triangleGauge = 5 / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u_max, hu_mem, _, heq⟩ := exists_isMaxOn_hyperbox_eq_hyperboxMaxGauge
      exampleRNeg_pos exampleRPos_pos isGauge_triangleGauge
    rw [← heq, triangleGauge_le_iff]; rw [← exampleHyperbox_def, mem_exampleHyperbox_iff] at hu_mem
    have hs3_2 : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
    have hm1 := mul_le_mul_of_nonneg_left hu_mem.1.2 hs3_2
    have hm2 := mul_le_mul_of_nonneg_left (neg_le_neg hu_mem.1.1) hs3_2
    exact ⟨by linarith [hu_mem.2.2], by nlinarith [sqrt_three_mul_self, hu_mem.2.1],
      by nlinarith [sqrt_three_mul_self, hu_mem.2.1]⟩
  · have hv4_mem : hyperboxVertex4 ∈ hyperbox exampleRNeg exampleRPos := by
      rw [← exampleHyperbox_def, mem_exampleHyperbox_iff]
      simp only [hyperboxVertex4_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith [sqrt_three_pos], le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    have h1 := le_polyhedralMaxFun triangleDualVec hyperboxVertex4 1
    rw [(inner_triangleDualVec hyperboxVertex4).2.1] at h1
    simp only [hyperboxVertex4_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h52 : 5 / 2 ≤ triangleGauge hyperboxVertex4 := by
      rw [triangleGauge_apply]; nlinarith [sqrt_three_mul_self]
    exact h52.trans (le_hyperboxMaxGauge_of_mem_hyperbox exampleRNeg_pos exampleRPos_pos
      isGauge_triangleGauge hv4_mem).2

/-- Counterexample at $b = (1, 1) \in \mathbb{R}^2_{++}$: `hyperboxVertex1 = (√3, 1)` gives
$\langle b, v_1 \rangle = \sqrt{3} + 1$, whereas `hyperboxVertex3 = (-√3, -2) ∈ exampleHyperbox`
achieves $\langle b, v_3 \rangle = -\sqrt{3} - 2 < \langle b, v_1 \rangle$. -/
theorem erratum_hyperbox_orthant_assignment_counterexample :
    let b : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
    0 < b 0 ∧ 0 < b 1 ∧ hyperboxVertex1 ∈ exampleHyperbox ∧ hyperboxVertex3 ∈ exampleHyperbox ∧
    leyvaOptimalVertex exampleRNeg exampleRPos b = hyperboxVertex3 ∧
    ⟪b, hyperboxVertex1⟫ = Real.sqrt 3 + 1 ∧ ⟪b, hyperboxVertex3⟫ = -Real.sqrt 3 - 2 ∧
    ⟪b, hyperboxVertex3⟫ < ⟪b, hyperboxVertex1⟫ := by
  intro b
  have hv1_mem : hyperboxVertex1 ∈ exampleHyperbox := by
    rw [mem_exampleHyperbox_iff]
    simp only [hyperboxVertex1_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by linarith [sqrt_three_pos], le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have hv3_mem : hyperboxVertex3 ∈ exampleHyperbox := by
    rw [mem_exampleHyperbox_iff]
    simp only [hyperboxVertex3_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨le_rfl, by linarith [sqrt_three_pos]⟩, ⟨le_rfl, by norm_num⟩⟩
  have hin1 : ⟪b, hyperboxVertex1⟫ = Real.sqrt 3 + 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [b, hyperboxVertex1_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  have hin3 : ⟪b, hyperboxVertex3⟫ = -Real.sqrt 3 - 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [b, hyperboxVertex3_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  exact ⟨by simp [b], by simp [b], hv1_mem, hv3_mem, by ext i; fin_cases i <;> simp [b],
    hin1, hin3, by linarith [sqrt_three_pos]⟩

/-! ### 4. Planar Nonlinear System, Drift-Typo Counterexample, Global CLF & SCP, and Triangle GAS -/

/-- Standard planar control input vector fields $g_0(x) = (1, 0)$ and $g_1(x) = (0, 1)$. -/
noncomputable def exampleInputs (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Function.const (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i (1 : ℝ))
/-- Definitional expansion of `exampleInputs`. -/
theorem exampleInputs_def (i : Fin 2) :
    exampleInputs i =
      Function.const (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i (1 : ℝ)) := by rfl
@[simp, grind =] theorem exampleInputs_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    exampleInputs i x = EuclideanSpace.single i (1 : ℝ) := by rfl
/-- Each control input channel `exampleInputs i` is globally continuous. -/
theorem continuous_exampleInputs (i : Fin 2) : Continuous (exampleInputs i) := continuous_const
/-- `inputLieDeriv exampleInputs quadraticLyapunov x` equals `x`. -/
@[simp] theorem inputLieDeriv_exampleInputs (x : EuclideanSpace ℝ (Fin 2)) :
    inputLieDeriv exampleInputs quadraticLyapunov x = x := by
  ext i; rw [inputLieDeriv_quadraticLyapunov_apply, exampleInputs_apply, PiLp.inner_apply,
    Fin.sum_univ_two]; fin_cases i <;> simp

/-- Planar drift $f_{\mathrm{typo}}(x_0, x_1)$ with $x_0^2 / (1 + x_1^2)$ in the second entry. -/
noncomputable def exampleDriftTypo (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2), x 0 / (1 + x 0 ^ 2) + x 0 ^ 2 / (1 + x 1 ^ 2)]
/-- Definitional expansion of `exampleDriftTypo`. -/
theorem exampleDriftTypo_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleDriftTypo x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2), x 0 / (1 + x 0 ^ 2) + x 0 ^ 2 / (1 + x 1 ^ 2)] := by rfl
@[simp, grind =] theorem exampleDriftTypo_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exampleDriftTypo x i =
      (![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2),
        x 0 / (1 + x 0 ^ 2) + x 0 ^ 2 / (1 + x 1 ^ 2)] : Fin 2 → ℝ) i := by rfl

/-- Counterexample at $x = (10, 1) \neq 0$: $\dot{V}(x, u) > 0$ for all $u \in
\mathrm{exampleHyperbox}$, refuting `IsCLF` on both `exampleHyperbox` and `triangleCVS`. -/
theorem erratum_exampleDriftTypo_not_isCLF :
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![10, 1]
    x ≠ 0 ∧ (∀ u ∈ exampleHyperbox, 0 < driftLieDeriv exampleDriftTypo quadraticLyapunov x +
      ⟪inputLieDeriv exampleInputs quadraticLyapunov x, u⟫) ∧
    ¬ IsCLF exampleDriftTypo exampleInputs exampleHyperbox quadraticLyapunov ∧
    ¬ IsCLF exampleDriftTypo exampleInputs triangleCVS quadraticLyapunov := by
  intro x
  have hx_ne : x ≠ 0 := fun h ↦ by
    simpa [x] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have ha_val : driftLieDeriv exampleDriftTypo quadraticLyapunov x =
      5 * Real.sqrt 3 + 5060 / 101 := by
    rw [driftLieDeriv_quadraticLyapunov, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [x, exampleDriftTypo_apply, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; ring
  have hall_pos : ∀ u ∈ exampleHyperbox, 0 < driftLieDeriv exampleDriftTypo quadraticLyapunov x +
      ⟪inputLieDeriv exampleInputs quadraticLyapunov x, u⟫ := by
    intro u hu; rw [mem_exampleHyperbox_iff] at hu
    rw [ha_val, inputLieDeriv_exampleInputs, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [x, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]; linarith [hu.1.1, hu.2.1, sqrt_three_lt_two]
  have hnot_box : ¬ IsCLF exampleDriftTypo exampleInputs exampleHyperbox quadraticLyapunov := by
    rw [isCLF_iff]; rintro hclf; obtain ⟨u, hu, hlt⟩ := hclf x hx_ne
    exact (hall_pos u hu).not_gt hlt
  exact ⟨hx_ne, hall_pos, hnot_box,
    fun hclf ↦ hnot_box (hclf.mono triangleCVS_subset_exampleHyperbox)⟩

/-- Consistent planar nonlinear drift vector field
$f(x_0, x_1) = \left(\frac{\sqrt{3} x_1}{1 + x_1^2},
\frac{x_0}{1 + x_0^2} + \frac{x_1^2}{1 + x_1^2}\right)$. -/
noncomputable def exampleDrift (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2), x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2)]
/-- Definitional expansion of `exampleDrift`. -/
theorem exampleDrift_def (x : EuclideanSpace ℝ (Fin 2)) :
    exampleDrift x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2), x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2)] := by rfl
@[simp, grind =] theorem exampleDrift_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    exampleDrift x i =
      (![Real.sqrt 3 * x 1 / (1 + x 1 ^ 2),
        x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2)] : Fin 2 → ℝ) i := by rfl

/-- `exampleDrift` is globally continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_exampleDrift : Continuous exampleDrift := by
  have hx0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
  have hx1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 / (1 + x 0 ^ 2)) :=
    hx0.div (continuous_const.add (hx0.pow 2)) fun x ↦ by dsimp only; positivity
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2 / (1 + x 1 ^ 2)) :=
    (hx1.pow 2).div (continuous_const.add (hx1.pow 2)) fun x ↦ by dsimp only; positivity
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact (continuous_const.mul hx1).div (continuous_const.add (hx1.pow 2)) fun x ↦ by
      dsimp only; positivity
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; exact hc0.add hc1

/-- `exampleDrift` vanishes at the origin. -/
@[simp] theorem exampleDrift_zero : exampleDrift 0 = 0 := by ext i; fin_cases i <;> simp

/-- Explicit expansion of `driftLieDeriv exampleDrift quadraticLyapunov x`. -/
theorem driftLieDeriv_exampleDrift (x : EuclideanSpace ℝ (Fin 2)) :
    driftLieDeriv exampleDrift quadraticLyapunov x = x 0 * (Real.sqrt 3 * x 1 / (1 + x 1 ^ 2)) +
      x 1 * (x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2)) := by
  rw [driftLieDeriv_quadraticLyapunov, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [exampleDrift_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]; ring

/-- Open-loop instability witness: at $x = (0, 1)$, $a(0, 1) = 1 / 2 > 0$. -/
theorem driftLieDeriv_exampleDrift_pos_at_e1 :
    0 < driftLieDeriv exampleDrift quadraticLyapunov
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) := by
  rw [driftLieDeriv_exampleDrift]
  simp only [WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Counterexample at $x = (1 / 10, 10) \neq 0$: the unswapped directional radius $r_2(x_2) = 1$
($x_2 \ge 0$), $2$ ($x_2 < 0$) violates $a(x) - (\sqrt{3}|x_0| + r_2(x_1)|x_1|) < 0$. -/
theorem erratum_unswapped_r2_fails_clf_inequality :
    let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 10, 10]
    x ≠ 0 ∧ 0 < driftLieDeriv exampleDrift quadraticLyapunov x -
      (Real.sqrt 3 * |x 0| + (if 0 ≤ x 1 then 1 else 2) * |x 1|) := by
  intro x
  refine ⟨fun h ↦ by simpa [x] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h, ?_⟩
  rw [driftLieDeriv_exampleDrift]
  change 0 < (1 / 10 : ℝ) * (Real.sqrt 3 * 10 / (1 + 10 ^ 2)) +
      10 * ((1 / 10) / (1 + (1 / 10) ^ 2) + 10 ^ 2 / (1 + 10 ^ 2)) -
      (Real.sqrt 3 * |1 / 10| + (if 0 ≤ (10 : ℝ) then 1 else 2) * |10|)
  have hge : (0 : ℝ) ≤ 10 := by norm_num
  rw [ite_eq_left_iff.mpr fun h ↦ (h hge).elim, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10),
    abs_of_nonneg hge]; linarith [sqrt_three_lt_two]

private lemma abs_div_one_add_sq_le_half (t : ℝ) : |t| / (1 + t ^ 2) ≤ 1 / 2 :=
  (div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)).mpr (by nlinarith [sq_nonneg (|t| - 1), sq_abs t])

private lemma mul_div_one_add_sq_le_half (s t : ℝ) : s * (t / (1 + t ^ 2)) ≤ |s| * (1 / 2) :=
  (le_abs_self _).trans <| by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    exact mul_le_mul_of_nonneg_left (abs_div_one_add_sq_le_half t) (abs_nonneg s)

private lemma max_zero_add_max_zero_neg (t : ℝ) : max 0 t + max 0 (-t) = |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_right ht, max_eq_left (neg_nonpos.mpr ht), abs_of_nonneg ht, add_zero]
  · rw [max_eq_left ht.le, max_eq_right (neg_nonneg.mpr ht.le), abs_of_neg ht, zero_add]

private lemma leyvaCoordTerm_example_zero (x : EuclideanSpace ℝ (Fin 2)) :
    leyvaCoordTerm exampleRNeg exampleRPos x 0 = Real.sqrt 3 * |x 0| := by
  rw [leyvaCoordTerm_def, exampleRNeg_zero, exampleRPos_zero]
  linear_combination Real.sqrt 3 * max_zero_add_max_zero_neg (x 0)

/-- Strict global hyperbox CLF inequality $a(x) - \mathrm{leyvaBetaR}(x) < 0$ for $x \neq 0$. -/
theorem driftLieDeriv_exampleDrift_sub_leyvaBetaR_neg {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    driftLieDeriv exampleDrift quadraticLyapunov x - leyvaBetaR exampleRNeg exampleRPos x < 0 := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := sqrt_three_pos
  have ht1 : x 0 * (Real.sqrt 3 * x 1 / (1 + x 1 ^ 2)) ≤ Real.sqrt 3 / 2 * |x 0| := by
    have hm := mul_le_mul_of_nonneg_left (mul_div_one_add_sq_le_half (x 0) (x 1)) hs3.le
    linarith [show x 0 * (Real.sqrt 3 * x 1 / (1 + x 1 ^ 2)) =
      Real.sqrt 3 * (x 0 * (x 1 / (1 + x 1 ^ 2))) by ring]
  have ht2 : x 1 * (x 0 / (1 + x 0 ^ 2)) ≤ 1 / 2 * |x 1| := by
    linarith [mul_div_one_add_sq_le_half (x 1) (x 0)]
  rw [driftLieDeriv_exampleDrift, leyvaBetaR_def, Fin.sum_univ_two, leyvaCoordTerm_example_zero,
    leyvaCoordTerm_def, exampleRNeg_one, exampleRPos_one]
  rcases lt_trichotomy (x 1) 0 with hx1_neg | hx1_zero | hx1_pos
  · have hcube_neg : x 1 * (x 1 ^ 2 / (1 + x 1 ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hx1_neg.le (by positivity)
    rw [max_eq_left hx1_neg.le, max_eq_right (neg_nonneg.mpr hx1_neg.le)]
    rw [abs_of_neg hx1_neg] at ht2; nlinarith [abs_nonneg (x 0)]
  · have hx0_ne : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1_zero])
    have hx0_pos : 0 < |x 0| := abs_pos.mpr hx0_ne
    simp only [hx1_zero, mul_zero, zero_div, add_zero, zero_mul, max_self, neg_zero]; nlinarith
  · have hcube_lt : x 1 * (x 1 ^ 2 / (1 + x 1 ^ 2)) < x 1 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 1 + x 1 ^ 2)]; nlinarith
    rw [max_eq_right hx1_pos.le, max_eq_left (neg_nonpos.mpr hx1_pos.le)]
    rw [abs_of_pos hx1_pos] at ht2; nlinarith [abs_nonneg (x 0)]

/-- `quadraticLyapunov` is a global CLF (`IsCLF`) for `(exampleDrift, exampleInputs)` on
`exampleHyperbox`. -/
theorem isCLF_exampleDrift_exampleHyperbox :
    IsCLF exampleDrift exampleInputs exampleHyperbox quadraticLyapunov := by
  rw [exampleHyperbox_def,
    isCLF_hyperbox_iff (fun i ↦ (exampleRNeg_pos i).le) (fun i ↦ (exampleRPos_pos i).le)]
  intro x hx; rw [inputLieDeriv_exampleInputs]
  exact driftLieDeriv_exampleDrift_sub_leyvaBetaR_neg hx

private lemma l1_le_leyvaBetaR_example (x : EuclideanSpace ℝ (Fin 2)) :
    |x 0| + |x 1| ≤ leyvaBetaR exampleRNeg exampleRPos x := by
  rw [leyvaBetaR_def, Fin.sum_univ_two, leyvaCoordTerm_example_zero, leyvaCoordTerm_def,
    exampleRNeg_one, exampleRPos_one]
  have h0 : |x 0| ≤ Real.sqrt 3 * |x 0| := by nlinarith [one_lt_sqrt_three, abs_nonneg (x 0)]
  linarith [max_zero_add_max_zero_neg (x 1), le_max_left 0 (x 1)]

/-- Small-control ratio limit $\lim_{x \to 0,\, x \neq 0} \frac{a(x)}{\beta(x)} = 0$ on
`exampleHyperbox`. -/
theorem tendsto_exampleDrift_div_leyvaBetaR_zero :
    Tendsto (fun x ↦ driftLieDeriv exampleDrift quadraticLyapunov x /
      leyvaBetaR exampleRNeg exampleRPos (inputLieDeriv exampleInputs quadraticLyapunov x))
      (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 →
      ‖driftLieDeriv exampleDrift quadraticLyapunov x /
        leyvaBetaR exampleRNeg exampleRPos (inputLieDeriv exampleInputs quadraticLyapunov x)‖ ≤
        2 * ‖x‖ + ‖x‖ ^ 2 := by
    intro x hx; rw [inputLieDeriv_exampleInputs, Real.norm_eq_abs, abs_div]
    have hl1_pos : 0 < |x 0| + |x 1| := by
      by_contra hle
      have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), abs_nonneg (x 1)])
      exact hx (by ext i; fin_cases i <;> simp [h0, h1])
    have hS_ge := l1_le_leyvaBetaR_example x
    have hS_pos : 0 < leyvaBetaR exampleRNeg exampleRPos x := lt_of_lt_of_le hl1_pos hS_ge
    rw [abs_of_pos hS_pos, div_le_iff₀ hS_pos]
    have hx0_le : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have hx1_le : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hd0 : (1 : ℝ) ≤ 1 + x 0 ^ 2 := by linarith [sq_nonneg (x 0)]
    have hd1 : (1 : ℝ) ≤ 1 + x 1 ^ 2 := by linarith [sq_nonneg (x 1)]
    have hpos0 : (0 : ℝ) < 1 + x 0 ^ 2 := by positivity
    have hpos1 : (0 : ℝ) < 1 + x 1 ^ 2 := by positivity
    have hb0 : |x 0 * (Real.sqrt 3 * x 1 / (1 + x 1 ^ 2))| ≤ 2 * ‖x‖ * |x 0| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos sqrt_three_pos, abs_of_pos hpos1]
      have hdiv : Real.sqrt 3 * |x 1| / (1 + x 1 ^ 2) ≤ 2 * ‖x‖ :=
        (div_le_self (by positivity) hd1).trans
          (by nlinarith [sqrt_three_lt_two, hx1_le, abs_nonneg (x 1)])
      nlinarith [abs_nonneg (x 0)]
    have hq0 : |x 0 / (1 + x 0 ^ 2)| ≤ ‖x‖ := by
      rw [abs_div, abs_of_pos hpos0]; exact (div_le_self (abs_nonneg _) hd0).trans hx0_le
    have hq1 : |x 1 ^ 2 / (1 + x 1 ^ 2)| ≤ ‖x‖ ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos hpos1]
      exact (div_le_self (sq_nonneg _) hd1).trans (pow_le_pow_left₀ (abs_nonneg _) hx1_le 2)
    have hb1 : |x 1 * (x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2))| ≤
        (‖x‖ + ‖x‖ ^ 2) * |x 1| := by
      rw [abs_mul, mul_comm (‖x‖ + ‖x‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hq0 hq1)) (abs_nonneg _)
    have ha_le : |driftLieDeriv exampleDrift quadraticLyapunov x| ≤
        (2 * ‖x‖ + ‖x‖ ^ 2) * (|x 0| + |x 1|) := by
      rw [driftLieDeriv_exampleDrift]
      have htri := abs_add_le (x 0 * (Real.sqrt 3 * x 1 / (1 + x 1 ^ 2)))
        (x 1 * (x 0 / (1 + x 0 ^ 2) + x 1 ^ 2 / (1 + x 1 ^ 2)))
      nlinarith [norm_nonneg x, abs_nonneg (x 0), abs_nonneg (x 1)]
    exact ha_le.trans (mul_le_mul_of_nonneg_left hS_ge (by positivity))
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖x‖ + ‖x‖ ^ 2) :=
    (continuous_const.mul continuous_norm).add (continuous_norm.pow 2)
  have h0 : 2 * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 0 := by
    simp
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun x hx ↦ hbound x hx)
    ((h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)

/-- `(exampleDrift, exampleInputs, quadraticLyapunov)` satisfies `HasSCP` with respect to
`hyperboxGauge exampleRNeg exampleRPos`. -/
theorem hasSCP_exampleDrift_exampleHyperbox :
    HasSCP exampleDrift exampleInputs (hyperboxGauge exampleRNeg exampleRPos) quadraticLyapunov :=
  (hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl exampleRNeg_pos exampleRPos_pos).mpr <|
    hasHyperboxSmallControl_of_tendsto_div_zero
      (fun i ↦ (exampleRNeg_pos i).le) (fun i ↦ (exampleRPos_pos i).le)
      (fun x hx ↦ by
        rw [inputLieDeriv_exampleInputs]; exact driftLieDeriv_exampleDrift_sub_leyvaBetaR_neg hx)
      tendsto_exampleDrift_div_leyvaBetaR_zero

/-- **Closed-Loop Global Asymptotic Stabilization on `exampleHyperbox`**: for every $\varepsilon >
0$, `leyvaHyperboxControl` is admissible on $H$, vanishes at $0$, makes $\dot{V} < 0$ away from
$0$, and globally asymptotically stabilizes $\dot{x} = f(x) + G(x) u^\varepsilon(x)$ on
$\mathbb{R}^2$. -/
theorem exampleHyperbox_globalAsymptoticallyStable {ε : ℝ} (hε : 0 < ε) :
    let u := leyvaHyperboxControl exampleRNeg exampleRPos exampleDrift exampleInputs
      quadraticLyapunov ε
    let F_box := fun x ↦ affineSystemField exampleDrift exampleInputs (u x) x
    u ∈ admissibleControls exampleHyperbox 2 ∧ u 0 = 0 ∧
    (∀ x ≠ 0, Dynamics.lieDeriv F_box quadraticLyapunov x < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), ODE.IsGlobalForwardODESol F_box Set.univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_box Set.univ 0 := by
  intro u F_box
  have hclf_box : IsCLF exampleDrift exampleInputs
      {v | ∀ i, -exampleRNeg i ≤ v i ∧ v i ≤ exampleRPos i} quadraticLyapunov := by
    rw [← hyperbox_def, ← exampleHyperbox_def]; exact isCLF_exampleDrift_exampleHyperbox
  have hscp_box :=
    (hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl exampleRNeg_pos exampleRPos_pos).mp
      hasSCP_exampleDrift_exampleHyperbox
  obtain ⟨hu_cont, hu_box, hu0, hdec, hex, hgas⟩ :=
    leyvaHyperbox_globalAsymptoticallyStable exampleRNeg_pos exampleRPos_pos hε
      continuous_exampleDrift exampleDrift_zero continuous_exampleInputs
      (isProperLyapunov_quadraticLyapunov 2) hclf_box hscp_box
  refine ⟨?_, hu0, hdec, hex, hgas⟩
  rw [mem_admissibleControls_iff]
  exact ⟨hu_cont, fun x ↦ by rw [exampleHyperbox_def, mem_hyperbox_iff]; exact hu_box x⟩

/-- **End-to-End Global Asymptotic Stabilization on the Planar Triangle $T$**: for every
$\varepsilon > 0$, the radially normalized feedback `normalizedFeedback` for `triangleGauge` is
continuous on $\mathbb{R}^2$ and valued in $T = \mathrm{conv}\{v_0, v_1, v_2\}$, vanishes at $0$,
has exact scaling factor $M = 5/2$ ($1/M = 2/5$), globally asymptotically stabilizes the
$(2/5)$-drift-scaled nonlinear system (and every $k$-scaled system with $k \ge 5/2$) despite
open-loop instability, and converges as $\varepsilon \to +\infty$ at every $x \neq 0$ to a boundary
point of $\partial T$. -/
theorem planarTriangle_globalAsymptoticallyStable {ε : ℝ} (hε : 0 < ε) :
    let w := normalizedFeedback exampleRNeg exampleRPos triangleGauge
      exampleDrift exampleInputs quadraticLyapunov ε
    let F_tri := fun x ↦ scaledAffineSystemField (5 / 2) exampleDrift exampleInputs (w x) x
    w ∈ admissibleControls triangleCVS 2 ∧ w 0 = 0 ∧
    hyperboxMaxGauge exampleRNeg exampleRPos triangleGauge = 5 / 2 ∧
    (∃ x_un : EuclideanSpace ℝ (Fin 2),
      0 < driftLieDeriv exampleDrift quadraticLyapunov x_un) ∧
    (∀ x ≠ 0, Dynamics.lieDeriv F_tri quadraticLyapunov x < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 2),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), ODE.IsGlobalForwardODESol F_tri Set.univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_tri Set.univ 0 ∧
    (∀ k ≥ 5 / 2, ODE.IsGloballyAsymptoticallyStableIn
      (fun x ↦ scaledAffineSystemField k exampleDrift exampleInputs (w x) x) Set.univ 0) ∧
    (∀ x ≠ 0, ∃ u_lim ∈ frontier triangleCVS,
      Tendsto (fun ε' ↦ normalizedFeedback exampleRNeg exampleRPos triangleGauge
        exampleDrift exampleInputs quadraticLyapunov ε' x) atTop (𝓝 u_lim)) := by
  intro w F_tri
  have hcomp_sub : IsCompact (cvsSublevel triangleGauge) :=
    cvsSublevel_triangleGauge_eq ▸ isCompact_triangleCVS
  have hsub_box : cvsSublevel triangleGauge ⊆ hyperbox exampleRNeg exampleRPos := by
    rw [cvsSublevel_triangleGauge_eq, ← exampleHyperbox_def]
    exact triangleCVS_subset_exampleHyperbox
  have hclf_box : IsCLF exampleDrift exampleInputs
      (hyperbox exampleRNeg exampleRPos) quadraticLyapunov :=
    exampleHyperbox_def ▸ isCLF_exampleDrift_exampleHyperbox
  obtain ⟨hw_adm, hw0, _, hdec_M, hex_M, hgas_M⟩ :=
    proposition_1_admissible_and_gas exampleRNeg_pos exampleRPos_pos isGauge_triangleGauge
      hcomp_sub hsub_box hε continuous_exampleDrift exampleDrift_zero continuous_exampleInputs
      (isProperLyapunov_quadraticLyapunov 2) hclf_box hasSCP_exampleDrift_exampleHyperbox
  rw [cvsSublevel_triangleGauge_eq] at hw_adm
  rw [hyperboxMaxGauge_triangleGauge_eq] at hdec_M hex_M hgas_M
  refine ⟨hw_adm, hw0, hyperboxMaxGauge_triangleGauge_eq,
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1], driftLieDeriv_exampleDrift_pos_at_e1⟩,
    hdec_M, hex_M, hgas_M, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← hyperboxMaxGauge_triangleGauge_eq] at hk
    exact (remark_2_scaled_instability_tradeoff exampleRNeg_pos exampleRPos_pos
      isGauge_triangleGauge hcomp_sub hsub_box hε continuous_exampleDrift exampleDrift_zero
      continuous_exampleInputs (isProperLyapunov_quadraticLyapunov 2) hclf_box
      hasSCP_exampleDrift_exampleHyperbox hk).2.2
  · have hb : inputLieDeriv exampleInputs quadraticLyapunov x ≠ 0 := by
      rwa [inputLieDeriv_exampleInputs]
    obtain ⟨_, htend, hfr, _⟩ :=
      tendsto_normalizedFeedback_atTop_mem_frontier exampleRNeg_pos exampleRPos_pos
        isGauge_triangleGauge hsub_box exampleDrift exampleInputs quadraticLyapunov hb
    rw [cvsSublevel_triangleGauge_eq] at hfr
    exact ⟨_, hfr, htend⟩

end Papers.arxiv_2112_02451
