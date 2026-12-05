module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov and S. S. Xudayarov,
   "Quadratic non-stochastic operators: Examples of splitted chaos", arXiv:2106.15958 (v1),
   https://arxiv.org/abs/2106.15958. Original paper copyright (c) 2021 U. A. Rozikov and
   S. S. Xudayarov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Topological.DevaneyChaos
public import Papers.arxiv_2106_15958.TwoDimReducedModel

/-!
# Two-Dimensional Non-Chaotic QnSO: Invariant Sets, Convergence, Errata, and Non-Chaoticity

This module completes the formalization of Section 4.2 (lines 580–757) of U. A. Rozikov and
S. S. Xudayarov, *Quadratic non-stochastic operators: Examples of splitted chaos*
(`arXiv:2106.15958v1`), building on `Papers.arxiv_2106_15958.TwoDimReducedModel`.

We define the five partition regions $M_1, \dots, M_5 \subseteq T$ and
$\hat M_1, \dots, \hat M_5 \subseteq S^2$, establish the valid parts of Lemma 1 together with
formal counterexamples refuting the literal invariance claim for $M_4, M_5$ and sharp repairs,
prove Subsection 2.3 and Theorem 3 convergence on $\hat M_1, \hat M_2, \hat M_3$ (with boundary
counterexamples), establish monotonicity and convergence of $P_n = z^{(n)}/y^{(n)}$ to
$(3 - a)/a$ and $\omega(x) \subseteq \hat M_3$ on $\hat M_4 \cup \hat M_5$ ($y_0, z_0 > 0$),
formalize and refute the literal Section 4.2 Conjecture against its interior repair, and prove
unconditional non-transitivity and non-Devaney-chaoticity on $S^2$, $\hat M_1$, $\hat M_2$,
$\hat M_3$, $\hat M_3 \cup \hat M_4$, and $\hat M_3 \cup \hat M_5$.

All declarations in this module live in `namespace Papers.arxiv_2106_15958`.

## Main declarations

- **Invariant partition regions $M_1, \dots, M_5$ and Lemma 1 (with repairs & disproofs)**:
  `triM1`, `triM2`, `triM3`, `triM4`, `triM5`,
  `simplexM1`, `simplexM2`, `simplexM3`, `simplexM4`,
  `simplexM5`, `twoDimTriangle_eq_union_triM`,
  `simplexSet_eq_union_simplexM`, `reducedPlanarOp_linear_invariant_eq`,
  `mapsTo_reducedPlanarOp_triM1`, `mapsTo_reducedPlanarOp_triM2`,
  `mapsTo_reducedPlanarOp_triM3`, `mapsTo_reducedPlanarOp_triM3_union_triM4`,
  `mapsTo_reducedPlanarOp_triM3_union_triM5`,
  `mapsTo_reducedPlanarOp_triM4_of_sum_lt_one`,
  `mapsTo_reducedPlanarOp_triM5_of_sum_lt_one`,
  `mapsTo_quadOp_simplexM1`, `mapsTo_quadOp_simplexM2`,
  `mapsTo_quadOp_simplexM3`, `mapsTo_quadOp_simplexM3_union_simplexM4`,
  `mapsTo_quadOp_simplexM3_union_simplexM5`,
  `not_mapsTo_reducedPlanarOp_triM4`, `not_mapsTo_reducedPlanarOp_triM5`,
  `not_mapsTo_reducedPlanarOp_triM4_interior_two_step`,
  `not_mapsTo_quadOp_simplexM4`, `not_mapsTo_quadOp_simplexM5`.
- **Subsection 2.3, Theorem 3, ratio convergence, and $\omega$-limit sets**:
  `tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo`,
  `tendsto_iterate_quadOp_simplexM1_boundary`,
  `counterexample_theorem3_simplexM1`,
  `tendsto_iterate_quadOp_simplexM2_of_one_mem_Ioo`,
  `tendsto_iterate_quadOp_simplexM2_boundary`,
  `counterexample_theorem3_simplexM2`,
  `simplexM3_rescaled_mem_Ioo`,
  `tendsto_iterate_quadOp_simplexM3_of_one_pos`,
  `ratioP`, `iterate_reducedPlanarOp_pos_of_pos`,
  `monotone_ratioP_triM4`, `strict_ratioP_step_triM4`,
  `tendsto_ratioP_triM4`, `antitone_ratioP_triM5`,
  `nonempty_discreteOmegaLimit_nonChaoticCubic`,
  `discreteOmegaLimit_nonChaoticCubic_subset_simplexM3`,
  `counterexample_simplexM4_edge_tendsto_fixedPtS3`,
  `counterexample_simplexM5_edge_tendsto_fixedPtS2`.
- **Section 4.2 Conjecture and non-chaoticity**:
  `section42Conjecture`, `section42InteriorConjecture`,
  `not_section42Conjecture`,
  `tendsto_fixedPtS4_of_mem_simplexM4_union_M5_of_zero_eq_zero`,
  `not_isTopologicallyTransitive_reducedPlanarOp_triangle`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexSet`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM1`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM2`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3_union_M4`,
  `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3_union_M5`.

## Source correspondence

- `RX-nsQSO.tex`, Section 4.2 (lines 659–757):
  - Lemma 1 & Eq. `\label{in}` (lines 659–687): `triM1`–`triM5`,
    `reducedPlanarOp_linear_invariant_eq`, valid invariance theorems, and errata
    counterexamples `not_mapsTo_reducedPlanarOp_triM4`,
    `not_mapsTo_reducedPlanarOp_triM5`,
    `not_mapsTo_reducedPlanarOp_triM4_interior_two_step`.
  - Subsection 2.3 & Theorem 3 (lines 688–750): `simplexM1`–`simplexM5`,
    `tendsto_iterate_quadOp_simplexM1_*`,
    `tendsto_iterate_quadOp_simplexM2_*`,
    `tendsto_iterate_quadOp_simplexM3_of_one_pos`, `monotone_ratioP_triM4`,
    `tendsto_ratioP_triM4`, `antitone_ratioP_triM5`,
    `discreteOmegaLimit_nonChaoticCubic_subset_simplexM3`.
  - Conjecture & non-chaoticity (lines 752–757): `section42Conjecture`,
    `section42InteriorConjecture`, `not_section42Conjecture`,
    `not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_*`.

## Formalization Notes

- **Lemma 1 (lines 663–680)**: The literal claim that $M_4$ and $M_5$ are invariant under $W$ is
  false for every $a \in (0, 3)$ because the $x = 0$ boundary ($y + z = 1$, e.g. $(1, 0) \in M_4$
  and $(0, 1) \in M_5$) maps into $M_3$ (`not_mapsTo_reducedPlanarOp_triM4`,
  `not_mapsTo_reducedPlanarOp_triM5`). Moreover, at $a = 1$ the interior point
  $(1/3, 1/3) \in M_4$ with $x = 1/3 > 0$ reaches $M_3$ in two iterates
  (`not_mapsTo_reducedPlanarOp_triM4_interior_two_step`), so even
  $\{p \in M_4 \mid p_1 + p_2 < 1\}$ fails invariance. Sharp repairs are 1-step preservation for
  $p_1 + p_2 < 1$ and full invariance of $M_3 \cup M_4$ and $M_3 \cup M_5$.
- **Subsection 2.3 Case $M_1$ (lines 698–701) & Theorem 3 Cases 2–3 (lines 742–745)**: The
  source states convergence to $s_2$ for all $z^{(0)} > 0$ on $\hat M_1$ and to $s_3$ for all
  $y^{(0)} > 0$ on $\hat M_2$, overlooking the vertices $(0, 0, 1) \in \hat M_1$ and
  $(0, 1, 0) \in \hat M_2$, which map in one step to $s_1$
  (`counterexample_theorem3_simplexM1`, `counterexample_theorem3_simplexM2`).
  Sharp convergence requires $z^{(0)} \in (0, 1)$ on $\hat M_1$ and $y^{(0)} \in (0, 1)$ on
  $\hat M_2$.
- **Theorem 3 Cases 4–5 (lines 746–747) & Conjecture (lines 752–754)**: On the boundary edges
  $z^{(0)} = 0$ of $\hat M_4$ and $y^{(0)} = 0$ of $\hat M_5$, orbits such as $(1/2, 1/2, 0)$
  and $(1/2, 0, 1/2)$ converge to $s_3 \notin \hat M_3$ and $s_2 \notin \hat M_3$
  (`counterexample_simplexM4_edge_tendsto_fixedPtS3`,
  `counterexample_simplexM5_edge_tendsto_fixedPtS2`), refuting literal
  `section42Conjecture` (`not_section42Conjecture`) and requiring
  $y_0 > 0, z_0 > 0$ for `section42InteriorConjecture` and $\omega(x) \subseteq \hat M_3$.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2106_15958

open Dynamics

private lemma swap_fin3 :
    Equiv.swap (1 : Fin 3) 2 0 = 0 ∧ Equiv.swap (1 : Fin 3) 2 1 = 2 ∧
      Equiv.swap (1 : Fin 3) 2 2 = 1 :=
  ⟨by decide, by decide, by decide⟩

/-! ### Invariant partition regions M₁..M₅ and Lemma 1 (with errata and sharp repairs) -/

section InvariantSetsAndLemmaOne

/-- Region $M_1 = \{(y, z) \in T \mid y = 0\}$. -/
def triM1 : Set (ℝ × ℝ) := {p ∈ twoDimTriangle | p.1 = 0}
/-- Definitional unfolding of `triM1`. -/
theorem triM1_def : triM1 = {p ∈ twoDimTriangle | p.1 = 0} := rfl
/-- Membership characterization for `triM1`. -/
@[simp, grind =] theorem mem_triM1_iff {p : ℝ × ℝ} : p ∈ triM1 ↔ p ∈ twoDimTriangle ∧ p.1 = 0 :=
  Iff.rfl
/-- Region $M_2 = \{(y, z) \in T \mid z = 0\}$. -/
def triM2 : Set (ℝ × ℝ) := {p ∈ twoDimTriangle | p.2 = 0}
/-- Definitional unfolding of `triM2`. -/
theorem triM2_def : triM2 = {p ∈ twoDimTriangle | p.2 = 0} := rfl
/-- Membership characterization for `triM2`. -/
@[simp, grind =] theorem mem_triM2_iff {p : ℝ × ℝ} : p ∈ triM2 ↔ p ∈ twoDimTriangle ∧ p.2 = 0 :=
  Iff.rfl
/-- Region $M_3(a) = \{(y, z) \in T \mid z = \frac{3 - a}{a} y\}$. -/
def triM3 (a : ℝ) : Set (ℝ × ℝ) := {p ∈ twoDimTriangle | p.2 = ((3 - a) / a) * p.1}
/-- Definitional unfolding of `triM3`. -/
theorem triM3_def (a : ℝ) : triM3 a = {p ∈ twoDimTriangle | p.2 = ((3 - a) / a) * p.1} := rfl
/-- Membership characterization for `triM3`. -/
@[simp, grind =] theorem mem_triM3_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ triM3 a ↔ p ∈ twoDimTriangle ∧ p.2 = ((3 - a) / a) * p.1 := Iff.rfl
/-- Region $M_4(a) = \{(y, z) \in T \mid z < \frac{3 - a}{a} y\}$. -/
def triM4 (a : ℝ) : Set (ℝ × ℝ) := {p ∈ twoDimTriangle | p.2 < ((3 - a) / a) * p.1}
/-- Definitional unfolding of `triM4`. -/
theorem triM4_def (a : ℝ) : triM4 a = {p ∈ twoDimTriangle | p.2 < ((3 - a) / a) * p.1} := rfl
/-- Membership characterization for `triM4`. -/
@[simp, grind =] theorem mem_triM4_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ triM4 a ↔ p ∈ twoDimTriangle ∧ p.2 < ((3 - a) / a) * p.1 := Iff.rfl
/-- Region $M_5(a) = \{(y, z) \in T \mid z > \frac{3 - a}{a} y\}$. -/
def triM5 (a : ℝ) : Set (ℝ × ℝ) := {p ∈ twoDimTriangle | ((3 - a) / a) * p.1 < p.2}
/-- Definitional unfolding of `triM5`. -/
theorem triM5_def (a : ℝ) : triM5 a = {p ∈ twoDimTriangle | ((3 - a) / a) * p.1 < p.2} := rfl
/-- Membership characterization for `triM5`. -/
@[simp, grind =] theorem mem_triM5_iff {a : ℝ} {p : ℝ × ℝ} :
    p ∈ triM5 a ↔ p ∈ twoDimTriangle ∧ ((3 - a) / a) * p.1 < p.2 := Iff.rfl
/-- Lifted region $\hat M_1 = \{x \in S^2 \mid (x_1, x_2) \in M_1\}$. -/
def simplexM1 : Set (Fin 3 → ℝ) := {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM1}
/-- Definitional unfolding of `simplexM1`. -/
theorem simplexM1_def : simplexM1 = {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM1} := rfl
/-- Membership characterization for `simplexM1`. -/
@[simp, grind =] theorem mem_simplexM1_iff {x : Fin 3 → ℝ} :
    x ∈ simplexM1 ↔ x ∈ simplexSet 3 ∧ (x 1, x 2) ∈ triM1 := Iff.rfl
/-- Lifted region $\hat M_2 = \{x \in S^2 \mid (x_1, x_2) \in M_2\}$. -/
def simplexM2 : Set (Fin 3 → ℝ) := {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM2}
/-- Definitional unfolding of `simplexM2`. -/
theorem simplexM2_def : simplexM2 = {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM2} := rfl
/-- Membership characterization for `simplexM2`. -/
@[simp, grind =] theorem mem_simplexM2_iff {x : Fin 3 → ℝ} :
    x ∈ simplexM2 ↔ x ∈ simplexSet 3 ∧ (x 1, x 2) ∈ triM2 := Iff.rfl
/-- Lifted region $\hat M_3(a) = \{x \in S^2 \mid (x_1, x_2) \in M_3(a)\}$. -/
def simplexM3 (a : ℝ) : Set (Fin 3 → ℝ) := {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM3 a}
/-- Definitional unfolding of `simplexM3`. -/
theorem simplexM3_def (a : ℝ) : simplexM3 a = {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM3 a} := rfl
/-- Membership characterization for `simplexM3`. -/
@[simp, grind =] theorem mem_simplexM3_iff {a : ℝ} {x : Fin 3 → ℝ} :
    x ∈ simplexM3 a ↔ x ∈ simplexSet 3 ∧ (x 1, x 2) ∈ triM3 a := Iff.rfl
/-- Lifted region $\hat M_4(a) = \{x \in S^2 \mid (x_1, x_2) \in M_4(a)\}$. -/
def simplexM4 (a : ℝ) : Set (Fin 3 → ℝ) := {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM4 a}
/-- Definitional unfolding of `simplexM4`. -/
theorem simplexM4_def (a : ℝ) : simplexM4 a = {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM4 a} := rfl
/-- Membership characterization for `simplexM4`. -/
@[simp, grind =] theorem mem_simplexM4_iff {a : ℝ} {x : Fin 3 → ℝ} :
    x ∈ simplexM4 a ↔ x ∈ simplexSet 3 ∧ (x 1, x 2) ∈ triM4 a := Iff.rfl
/-- Lifted region $\hat M_5(a) = \{x \in S^2 \mid (x_1, x_2) \in M_5(a)\}$. -/
def simplexM5 (a : ℝ) : Set (Fin 3 → ℝ) := {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM5 a}
/-- Definitional unfolding of `simplexM5`. -/
theorem simplexM5_def (a : ℝ) : simplexM5 a = {x ∈ simplexSet 3 | (x 1, x 2) ∈ triM5 a} := rfl
/-- Membership characterization for `simplexM5`. -/
@[simp, grind =] theorem mem_simplexM5_iff {a : ℝ} {x : Fin 3 → ℝ} :
    x ∈ simplexM5 a ↔ x ∈ simplexSet 3 ∧ (x 1, x 2) ∈ triM5 a := Iff.rfl
/-- Partition of `twoDimTriangle` as the union of $M_1, \dots, M_5$. -/
theorem twoDimTriangle_eq_union_triM (a : ℝ) :
    twoDimTriangle = triM1 ∪ triM2 ∪ triM3 a ∪ triM4 a ∪ triM5 a := by
  ext p; constructor
  · intro hp
    rcases lt_trichotomy p.2 (((3 - a) / a) * p.1) with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hp, hlt⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hp, heq⟩))
    · exact Or.inr ⟨hp, hgt⟩
  · rintro ((((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
/-- Partition of `simplexSet 3` as the union of $\hat M_1, \dots, \hat M_5$. -/
theorem simplexSet_eq_union_simplexM (a : ℝ) :
    simplexSet 3 = simplexM1 ∪ simplexM2 ∪ simplexM3 a ∪ simplexM4 a ∪ simplexM5 a := by
  ext x; constructor
  · intro hx
    have htri := mem_twoDimTriangle_of_mem_simplexSet hx
    rcases lt_trichotomy (x 2) (((3 - a) / a) * x 1) with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hx, htri, hlt⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hx, htri, heq⟩))
    · exact Or.inr ⟨hx, htri, hgt⟩
  · rintro ((((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
/-- Algebraic invariant identity for the reduced planar operator `reducedPlanarOp a`:
$(3 - a) y' - a z' = 3 (1 - y - z) ((3 - a) y - a z)$. -/
theorem reducedPlanarOp_linear_invariant_eq (a : ℝ) (p : ℝ × ℝ) :
    (3 - a) * (reducedPlanarOp a p).1 - a * (reducedPlanarOp a p).2 =
      3 * (1 - p.1 - p.2) * ((3 - a) * p.1 - a * p.2) := by
  rw [reducedPlanarOp_apply]; ring

private lemma linear_invariant_sign_iff {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    (p.2 < ((3 - a) / a) * p.1 ↔ 0 < (3 - a) * p.1 - a * p.2) ∧
      (((3 - a) / a) * p.1 < p.2 ↔ (3 - a) * p.1 - a * p.2 < 0) ∧
      (p.2 = ((3 - a) / a) * p.1 ↔ (3 - a) * p.1 - a * p.2 = 0) := by
  have hm : a * (((3 - a) / a) * p.1) = (3 - a) * p.1 := by field_simp [ha.ne']
  have h1 : p.2 < ((3 - a) / a) * p.1 ↔ a * p.2 < (3 - a) * p.1 := by
    rw [← mul_lt_mul_iff_right₀ ha, hm]
  have h2 : ((3 - a) / a) * p.1 < p.2 ↔ (3 - a) * p.1 < a * p.2 := by
    rw [← mul_lt_mul_iff_right₀ ha, hm]
  have h3 : p.2 = ((3 - a) / a) * p.1 ↔ a * p.2 = (3 - a) * p.1 := by
    rw [← mul_right_inj' ha.ne', hm]
  exact ⟨h1.trans ⟨sub_pos.mpr, sub_pos.mp⟩, h2.trans ⟨sub_neg.mpr, sub_neg.mp⟩,
    h3.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
/-- For $a \in [0, 3]$, $M_1$ (`triM1`) is forward invariant under `reducedPlanarOp a`. -/
theorem mapsTo_reducedPlanarOp_triM1 {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (reducedPlanarOp a) triM1 triM1 := fun p hp ↦ by
  rw [mem_triM1_iff] at hp ⊢
  refine ⟨mapsTo_reducedPlanarOp_twoDimTriangle ha hp.1, ?_⟩
  rw [reducedPlanarOp_apply, hp.2, zero_mul]
/-- For $a \in [0, 3]$, $M_2$ (`triM2`) is forward invariant under `reducedPlanarOp a`. -/
theorem mapsTo_reducedPlanarOp_triM2 {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (reducedPlanarOp a) triM2 triM2 := fun p hp ↦ by
  rw [mem_triM2_iff] at hp ⊢
  refine ⟨mapsTo_reducedPlanarOp_twoDimTriangle ha hp.1, ?_⟩
  rw [reducedPlanarOp_apply, hp.2, zero_mul]
/-- For $a \in (0, 3)$, $M_3(a)$ (`triM3 a`) is forward invariant under `reducedPlanarOp a`. -/
theorem mapsTo_reducedPlanarOp_triM3 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (reducedPlanarOp a) (triM3 a) (triM3 a) := fun p hp ↦ by
  rw [mem_triM3_iff] at hp ⊢
  refine ⟨mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩ hp.1, ?_⟩
  have hinv := reducedPlanarOp_linear_invariant_eq a p
  rw [(linear_invariant_sign_iff ha.1 p).2.2.mp hp.2, mul_zero] at hinv
  exact (linear_invariant_sign_iff ha.1 _).2.2.mpr hinv
/-- For $a \in (0, 3)$, $M_3(a) \cup M_4(a)$ is forward invariant under `reducedPlanarOp a`. -/
theorem mapsTo_reducedPlanarOp_triM3_union_triM4 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (reducedPlanarOp a) (triM3 a ∪ triM4 a) (triM3 a ∪ triM4 a) := fun p hp ↦ by
  have htri : p ∈ twoDimTriangle := hp.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have htri' := mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩ htri
  have hnonneg : 0 ≤ (3 - a) * p.1 - a * p.2 := hp.elim
    (fun h3 ↦ ((linear_invariant_sign_iff ha.1 p).2.2.mp h3.2).ge)
    (fun h4 ↦ ((linear_invariant_sign_iff ha.1 p).1.mp h4.2).le)
  have hx : 0 ≤ 1 - p.1 - p.2 := by linarith [(mem_twoDimTriangle_iff.mp htri).2.2]
  have hinv : 0 ≤ (3 - a) * (reducedPlanarOp a p).1 - a * (reducedPlanarOp a p).2 := by
    rw [reducedPlanarOp_linear_invariant_eq]; positivity
  rcases eq_or_lt_of_le hinv with heq | hpos
  · exact Or.inl ⟨htri', (linear_invariant_sign_iff ha.1 _).2.2.mpr heq.symm⟩
  · exact Or.inr ⟨htri', (linear_invariant_sign_iff ha.1 _).1.mpr hpos⟩

/-- For $a \in (0, 3)$, $M_3(a) \cup M_5(a)$ is forward invariant under `reducedPlanarOp a`. -/
theorem mapsTo_reducedPlanarOp_triM3_union_triM5 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (reducedPlanarOp a) (triM3 a ∪ triM5 a) (triM3 a ∪ triM5 a) := fun p hp ↦ by
  have htri : p ∈ twoDimTriangle := hp.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have htri' := mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩ htri
  have hnonpos : (3 - a) * p.1 - a * p.2 ≤ 0 := hp.elim
    (fun h3 ↦ ((linear_invariant_sign_iff ha.1 p).2.2.mp h3.2).le)
    (fun h5 ↦ ((linear_invariant_sign_iff ha.1 p).2.1.mp h5.2).le)
  have hx : 0 ≤ 1 - p.1 - p.2 := by linarith [(mem_twoDimTriangle_iff.mp htri).2.2]
  have hinv : (3 - a) * (reducedPlanarOp a p).1 - a * (reducedPlanarOp a p).2 ≤ 0 := by
    rw [reducedPlanarOp_linear_invariant_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hx) hnonpos
  rcases eq_or_lt_of_le hinv with heq | hneg
  · exact Or.inl ⟨htri', (linear_invariant_sign_iff ha.1 _).2.2.mpr heq⟩
  · exact Or.inr ⟨htri', (linear_invariant_sign_iff ha.1 _).2.1.mpr hneg⟩

/-- Single-step open-domain preservation for $M_4(a)$: if $a \in (0, 3)$, $p \in M_4(a)$, and
$p_1 + p_2 < 1$ ($x > 0$), then `reducedPlanarOp a p ∈ triM4 a`. -/
theorem mapsTo_reducedPlanarOp_triM4_of_sum_lt_one {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ}
    (hp : p ∈ triM4 a) (hx : p.1 + p.2 < 1) : reducedPlanarOp a p ∈ triM4 a := by
  refine ⟨mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩ hp.1, ?_⟩
  have hinv : 0 < (3 - a) * (reducedPlanarOp a p).1 - a * (reducedPlanarOp a p).2 := by
    rw [reducedPlanarOp_linear_invariant_eq]
    exact mul_pos (mul_pos (by norm_num) (by linarith))
      ((linear_invariant_sign_iff ha.1 p).1.mp hp.2)
  exact (linear_invariant_sign_iff ha.1 _).1.mpr hinv

/-- Single-step open-domain preservation for $M_5(a)$: if $a \in (0, 3)$, $p \in M_5(a)$, and
$p_1 + p_2 < 1$ ($x > 0$), then `reducedPlanarOp a p ∈ triM5 a`. -/
theorem mapsTo_reducedPlanarOp_triM5_of_sum_lt_one {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ}
    (hp : p ∈ triM5 a) (hx : p.1 + p.2 < 1) : reducedPlanarOp a p ∈ triM5 a := by
  refine ⟨mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩ hp.1, ?_⟩
  have hinv : (3 - a) * (reducedPlanarOp a p).1 - a * (reducedPlanarOp a p).2 < 0 := by
    rw [reducedPlanarOp_linear_invariant_eq]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith))
      ((linear_invariant_sign_iff ha.1 p).2.1.mp hp.2)
  exact (linear_invariant_sign_iff ha.1 _).2.1.mpr hinv

private lemma mapsTo_lift_of_tri {a : ℝ} (ha : a ∈ Icc 0 3) {S : Set (ℝ × ℝ)}
    (hS : Set.MapsTo (reducedPlanarOp a) S S) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) {x ∈ simplexSet 3 | (x 1, x 2) ∈ S}
      {x ∈ simplexSet 3 | (x 1, x 2) ∈ S} := fun x hx ↦ by
  refine ⟨mapsTo_quadOp_nonChaoticCubic ha hx.1, ?_⟩
  rw [quadOp_nonChaoticCubic_proj_eq a hx.1]; exact hS hx.2

/-- Lifted invariance of $\hat M_1$ under $V_3$ for $a \in [0, 3]$. -/
theorem mapsTo_quadOp_simplexM1 {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) simplexM1 simplexM1 :=
  mapsTo_lift_of_tri ha (mapsTo_reducedPlanarOp_triM1 ha)
/-- Lifted invariance of $\hat M_2$ under $V_3$ for $a \in [0, 3]$. -/
theorem mapsTo_quadOp_simplexM2 {a : ℝ} (ha : a ∈ Icc 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) simplexM2 simplexM2 :=
  mapsTo_lift_of_tri ha (mapsTo_reducedPlanarOp_triM2 ha)
/-- Lifted invariance of $\hat M_3(a)$ under $V_3$ for $a \in (0, 3)$. -/
theorem mapsTo_quadOp_simplexM3 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a)) (simplexM3 a) (simplexM3 a) :=
  mapsTo_lift_of_tri ⟨ha.1.le, ha.2.le⟩ (mapsTo_reducedPlanarOp_triM3 ha)

/-- Lifted invariance of $\hat M_3(a) \cup \hat M_4(a)$ under $V_3$ for $a \in (0, 3)$. -/
theorem mapsTo_quadOp_simplexM3_union_simplexM4 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a))
      (simplexM3 a ∪ simplexM4 a) (simplexM3 a ∪ simplexM4 a) := fun x hx ↦ by
  have hxS : x ∈ simplexSet 3 := hx.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hxS' := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩ hxS
  have htri' : (quadOp (nonChaoticCubic a) x 1, quadOp (nonChaoticCubic a) x 2) ∈
      triM3 a ∪ triM4 a := by
    rw [quadOp_nonChaoticCubic_proj_eq a hxS]
    exact mapsTo_reducedPlanarOp_triM3_union_triM4 ha
      (hx.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  exact htri'.elim (fun h ↦ Or.inl ⟨hxS', h⟩) (fun h ↦ Or.inr ⟨hxS', h⟩)

/-- Lifted invariance of $\hat M_3(a) \cup \hat M_5(a)$ under $V_3$ for $a \in (0, 3)$. -/
theorem mapsTo_quadOp_simplexM3_union_simplexM5 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    Set.MapsTo (quadOp (nonChaoticCubic a))
      (simplexM3 a ∪ simplexM5 a) (simplexM3 a ∪ simplexM5 a) := fun x hx ↦ by
  have hxS : x ∈ simplexSet 3 := hx.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hxS' := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩ hxS
  have htri' : (quadOp (nonChaoticCubic a) x 1, quadOp (nonChaoticCubic a) x 2) ∈
      triM3 a ∪ triM5 a := by
    rw [quadOp_nonChaoticCubic_proj_eq a hxS]
    exact mapsTo_reducedPlanarOp_triM3_union_triM5 ha
      (hx.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2))
  exact htri'.elim (fun h ↦ Or.inl ⟨hxS', h⟩) (fun h ↦ Or.inr ⟨hxS', h⟩)

/-- For every $a \in (0, 3)$, $M_4(a)$ is not forward invariant under `reducedPlanarOp a`,
witnessed by $(1, 0) \in M_4(a)$ mapping to $(0, 0) \in M_3(a) \setminus M_4(a)$. -/
theorem not_mapsTo_reducedPlanarOp_triM4 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    ¬ Set.MapsTo (reducedPlanarOp a) (triM4 a) (triM4 a) := by
  intro hmaps
  have himg := hmaps (x := ((1 : ℝ), (0 : ℝ)))
    ⟨by norm_num, by rw [mul_one]; exact div_pos (sub_pos.mpr ha.2) ha.1⟩
  rw [mem_triM4_iff, reducedPlanarOp_apply] at himg; norm_num at himg

/-- For every $a \in \mathbb{R}$, $M_5(a)$ is not forward invariant under `reducedPlanarOp a`,
witnessed by $(0, 1) \in M_5(a)$ mapping to $(0, 0) \in M_3(a) \setminus M_5(a)$. -/
theorem not_mapsTo_reducedPlanarOp_triM5 (a : ℝ) :
    ¬ Set.MapsTo (reducedPlanarOp a) (triM5 a) (triM5 a) := by
  intro hmaps
  have himg := hmaps (x := ((0 : ℝ), (1 : ℝ))) (by norm_num)
  rw [mem_triM5_iff, reducedPlanarOp_apply] at himg; norm_num at himg

/-- At $a = 1$, $(1/3, 1/3) \in M_4(1)$ satisfies $1/3 + 1/3 < 1$ ($x = 1/3 > 0$), yet
$W^2(1/3, 1/3) = (20/81, 40/81) \in M_3(1) \setminus M_4(1)$, so $\{p \in M_4(1) \mid
p_1 + p_2 < 1\}$ is not invariant under `reducedPlanarOp 1`. -/
theorem not_mapsTo_reducedPlanarOp_triM4_interior_two_step :
    ((1 / 3 : ℝ), 1 / 3) ∈ triM4 1 ∧ ((1 / 3 : ℝ) + 1 / 3 < 1) ∧
      (reducedPlanarOp 1)^[2] (1 / 3, 1 / 3) = (20 / 81, 40 / 81) ∧
      (reducedPlanarOp 1)^[2] (1 / 3, 1 / 3) ∈ triM3 1 ∧
      (reducedPlanarOp 1)^[2] (1 / 3, 1 / 3) ∉ triM4 1 := by
  have hiter : (reducedPlanarOp 1)^[2] (1 / 3, 1 / 3) = (20 / 81, 40 / 81) := by
    change reducedPlanarOp 1 (reducedPlanarOp 1 (1 / 3, 1 / 3)) = (20 / 81, 40 / 81)
    simp [reducedPlanarOp_apply]; norm_num
  refine ⟨by norm_num [mem_triM4_iff, mem_twoDimTriangle_iff], by norm_num, hiter,
    by rw [hiter, mem_triM3_iff, mem_twoDimTriangle_iff]; norm_num,
    by rw [hiter, mem_triM4_iff]; norm_num⟩

/-- For every $a \in (0, 3)$, $\hat M_4(a)$ is not invariant under `quadOp (nonChaoticCubic a)`.
-/
theorem not_mapsTo_quadOp_simplexM4 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    ¬ Set.MapsTo (quadOp (nonChaoticCubic a)) (simplexM4 a) (simplexM4 a) := by
  intro hmaps
  let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hx : x ∈ simplexM4 a := by
    rw [mem_simplexM4_iff, mem_simplexSet_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x]⟩, by norm_num [x], ?_⟩
    simp only [x, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one]
    exact div_pos (sub_pos.mpr ha.2) ha.1
  have himg := hmaps hx; rw [mem_simplexM4_iff, mem_triM4_iff] at himg; simp [x] at himg

/-- For every $a \in \mathbb{R}$, $\hat M_5(a)$ is not invariant under `quadOp (nonChaoticCubic a)`.
-/
theorem not_mapsTo_quadOp_simplexM5 (a : ℝ) :
    ¬ Set.MapsTo (quadOp (nonChaoticCubic a)) (simplexM5 a) (simplexM5 a) := by
  intro hmaps
  let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hx : x ∈ simplexM5 a := by
    rw [mem_simplexM5_iff, mem_simplexSet_iff]
    exact ⟨⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x]⟩,
      by norm_num [x], by norm_num [x]⟩
  have himg := hmaps hx; rw [mem_simplexM5_iff, mem_triM5_iff] at himg; simp [x] at himg

end InvariantSetsAndLemmaOne

/-! ### Subsection 2.3, Theorem 3, ratio convergence, and ω-limit sets -/

section TrajectoryConvergenceAndOmegaLimit

/-- For $a \in [0, 3]$ and $x \in \hat M_1$ with $x_2 \in (0, 1)$,
`((quadOp (nonChaoticCubic a))^[n] x)` converges to $s_2 = (1/3, 0, 2/3)$. -/
theorem tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo {a : ℝ} (ha : a ∈ Icc 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexM1) (hx2 : x 2 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS2) := by
  let V := quadOp (nonChaoticCubic a)
  have hx_mem : ∀ n : ℕ, V^[n] x ∈ simplexM1 := fun n ↦ (mapsTo_quadOp_simplexM1 ha).iterate n hx
  have hy_zero : ∀ n : ℕ, (V^[n] x) 1 = 0 := fun n ↦ (hx_mem n).2.2
  have hz_eq : ∀ n : ℕ, (V^[n] x) 2 = (logisticMap 3)^[n] (x 2) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hsum : (V^[n] x) 0 + (V^[n] x) 1 + (V^[n] x) 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet (hx_mem n).1
      have hx0 : (V^[n] x) 0 = 1 - (V^[n] x) 2 := by linarith [hy_zero n]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only [V]
      rw [quadOp_nonChaoticCubic_two_apply, hy_zero n, hx0, ih, logisticMap_apply]; ring
  have hz_tend : Tendsto (fun n ↦ (V^[n] x) 2) atTop (nhds (2 / 3)) := by
    simpa [hz_eq] using tendsto_iterate_logisticMap_three_of_mem_Ioo hx2
  have hx_tend : Tendsto (fun n ↦ (V^[n] x) 0) atTop (nhds (1 / 3)) := by
    rw [show (fun n ↦ (V^[n] x) 0) = fun n ↦ 1 - (V^[n] x) 2 from funext fun n ↦ by
      have hsum : (V^[n] x) 0 + (V^[n] x) 1 + (V^[n] x) 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet (hx_mem n).1
      linarith [hy_zero n]]
    convert tendsto_const_nhds.sub hz_tend using 2; norm_num
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [fixedPtS2_apply] using hx_tend
  · simpa [fixedPtS2_apply] using
      (tendsto_const_nhds (x := (0 : ℝ))).congr (fun n ↦ (hy_zero n).symm)
  · simpa [fixedPtS2_apply] using hz_tend

/-- Boundary trajectories on $\hat M_1$ ($x_2 = 0$ or $x_2 = 1$) reach $s_1$ in at most one step.
-/
theorem tendsto_iterate_quadOp_simplexM1_boundary {a : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ simplexM1)
    (hx2 : x 2 = 0 ∨ x 2 = 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS1) := by
  have hsum : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hx.1
  have hy : x 1 = 0 := hx.2.2
  have h02 : (x 0 = 1 ∧ x 2 = 0) ∨ (x 0 = 0 ∧ x 2 = 1) := by
    rcases hx2 with hz0 | hz1
    · exact Or.inl ⟨by linarith, hz0⟩
    · exact Or.inr ⟨by linarith, hz1⟩
  have hstep1 : quadOp (nonChaoticCubic a) x = fixedPtS1 := funext fun i ↦ match i with
    | 0 => by rw [quadOp_nonChaoticCubic_zero_apply, fixedPtS1_apply]
              rcases h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> simp [h0, hy, h2]
    | 1 => by rw [quadOp_nonChaoticCubic_one_apply, fixedPtS1_apply, hy]; simp
    | 2 => by rw [quadOp_nonChaoticCubic_two_apply, fixedPtS1_apply]
              rcases h02 with ⟨h0, h2⟩ | ⟨h0, h2⟩ <;> simp [h0, hy, h2]
  have hfix : quadOp (nonChaoticCubic a) fixedPtS1 = fixedPtS1 := funext fun i ↦ match i with
    | 0 => by rw [quadOp_nonChaoticCubic_zero_apply, fixedPtS1_apply]; simp
    | 1 => by rw [quadOp_nonChaoticCubic_one_apply, fixedPtS1_apply]; simp
    | 2 => by rw [quadOp_nonChaoticCubic_two_apply, fixedPtS1_apply]; simp
  have htail : ∀ n ≥ 1, (quadOp (nonChaoticCubic a))^[n] x = fixedPtS1 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, hstep1]
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih (by omega), hfix]
  exact tendsto_atTop_of_eventually_const (i₀ := 1) htail

/-- At boundary points $x \in \hat M_1$ with $x_2 = 0$ or $x_2 = 1$,
$(V_3)^n(x) = s_1 = (1, 0, 0)$ for all $n \ge 1$. -/
theorem counterexample_theorem3_simplexM1 (a : ℝ) :
    let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
    x ∈ simplexM1 ∧ x 0 ≠ 1 ∧ 0 < x 2 ∧
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS1) ∧
      fixedPtS1 ≠ fixedPtS2 := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hxS : x ∈ simplexSet 3 := by
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x]⟩
  have hx : x ∈ simplexM1 := ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by norm_num [x]⟩
  refine ⟨hx, by norm_num [x], by norm_num [x],
    tendsto_iterate_quadOp_simplexM1_boundary hx (Or.inr (by norm_num [x])), fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  norm_num [fixedPtS1_apply, fixedPtS2_apply] at h0

/-- For $a \in [0, 3]$ and $x \in \hat M_2$ with $x_1 \in (0, 1)$,
`((quadOp (nonChaoticCubic a))^[n] x)` converges to $s_3 = (1/3, 2/3, 0)$. -/
theorem tendsto_iterate_quadOp_simplexM2_of_one_mem_Ioo {a : ℝ} (ha : a ∈ Icc 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexM2) (hx1 : x 1 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS3) := by
  have ⟨h0, h1, h2⟩ := swap_fin3
  have hx' : x ∘ Equiv.swap (1 : Fin 3) 2 ∈ simplexM1 :=
    ⟨mem_simplexSet_swap hx.1, mem_twoDimTriangle_of_mem_simplexSet (mem_simplexSet_swap hx.1),
      by simpa [Function.comp_apply, h1] using hx.2.2⟩
  have hlim := tendsto_iterate_quadOp_swap (a := 3 - a)
    (tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo ⟨by linarith [ha.2], by linarith [ha.1]⟩
      hx' (by simpa [Function.comp_apply, h2] using hx1))
  rw [show 3 - (3 - a) = a by ring] at hlim
  rwa [show fixedPtS2 ∘ Equiv.swap (1 : Fin 3) 2 = fixedPtS3 from by
    ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1, h2]] at hlim

/-- Boundary trajectories on $\hat M_2$ ($x_1 = 0$ or $x_1 = 1$) reach $s_1$ in at most one step.
-/
theorem tendsto_iterate_quadOp_simplexM2_boundary {a : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ simplexM2)
    (hx1 : x 1 = 0 ∨ x 1 = 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS1) := by
  have ⟨h0, h1, h2⟩ := swap_fin3
  have hx' : x ∘ Equiv.swap (1 : Fin 3) 2 ∈ simplexM1 :=
    ⟨mem_simplexSet_swap hx.1, mem_twoDimTriangle_of_mem_simplexSet (mem_simplexSet_swap hx.1),
      by simpa [Function.comp_apply, h1] using hx.2.2⟩
  have hlim := tendsto_iterate_quadOp_swap (a := 3 - a)
    (tendsto_iterate_quadOp_simplexM1_boundary (a := 3 - a) hx'
      (by simpa [Function.comp_apply, h2] using hx1))
  rw [show 3 - (3 - a) = a by ring] at hlim
  rwa [show fixedPtS1 ∘ Equiv.swap (1 : Fin 3) 2 = fixedPtS1 from by
    ext i; fin_cases i <;> simp [Function.comp_apply, h0, h1, h2]] at hlim

/-- At the vertex $(0, 1, 0) \in \hat M_2$, $x_0 = 0 \ne 1$ and $x_1 = 1 > 0$, yet
$V_3^n(0, 1, 0) = s_1 \ne s_3$ for all $n \ge 1$. -/
theorem counterexample_theorem3_simplexM2 (a : ℝ) :
    let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
    x ∈ simplexM2 ∧ x 0 ≠ 1 ∧ 0 < x 1 ∧
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS1) ∧
      fixedPtS1 ≠ fixedPtS3 := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hxS : x ∈ simplexSet 3 := by
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [x]⟩
  have hx : x ∈ simplexM2 := ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by norm_num [x]⟩
  refine ⟨hx, by norm_num [x], by norm_num [x],
    tendsto_iterate_quadOp_simplexM2_boundary hx (Or.inr (by norm_num [x])), fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  norm_num [fixedPtS1_apply, fixedPtS3_apply] at h0

/-- Rescaled coordinate $(a^2 - 3a + 9)/(3a) \cdot x_1$ on $\hat M_3(a)$ with $x_1 > 0$ lies
unconditionally in $(0, 1)$ for every $a \in (0, 3)$. -/
theorem simplexM3_rescaled_mem_Ioo {a : ℝ} (ha : a ∈ Ioo 0 3) {x : Fin 3 → ℝ}
    (hx : x ∈ simplexM3 a) (hx1 : 0 < x 1) :
    ((a ^ 2 - 3 * a + 9) / (3 * a)) * x 1 ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < a ^ 2 - 3 * a + 9 := by nlinarith [sq_nonneg (a - 3 / 2)]
  have hc : 0 < (a ^ 2 - 3 * a + 9) / (3 * a) := div_pos hd (mul_pos (by norm_num) ha.1)
  have hsum : x 1 + x 2 ≤ 1 := (mem_twoDimTriangle_iff.mp hx.2.1).2.2
  have hz : x 2 = ((3 - a) / a) * x 1 := hx.2.2
  have hy_le : x 1 ≤ a / 3 := by
    have h1 : (3 / a) * x 1 ≤ 1 := by
      calc (3 / a) * x 1 = x 1 + ((3 - a) / a) * x 1 := by field_simp [ha.1.ne']; ring
        _ = x 1 + x 2 := by rw [hz]
        _ ≤ 1 := hsum
    calc x 1 = (a / 3) * ((3 / a) * x 1) := by field_simp [ha.1.ne']
      _ ≤ (a / 3) * 1 := mul_le_mul_of_nonneg_left h1 (div_nonneg ha.1.le (by norm_num))
      _ = a / 3 := mul_one _
  refine ⟨mul_pos hc hx1, ?_⟩
  calc ((a ^ 2 - 3 * a + 9) / (3 * a)) * x 1
      ≤ ((a ^ 2 - 3 * a + 9) / (3 * a)) * (a / 3) := mul_le_mul_of_nonneg_left hy_le hc.le
    _ = (a ^ 2 - 3 * a + 9) / 9 := by field_simp [ha.1.ne']; ring
    _ < 1 := by rw [div_lt_one (by norm_num)]; nlinarith [ha.1, ha.2]

/-- For every $a \in (0, 3)$ and every $x \in \hat M_3(a)$ with $x_1 > 0$,
`((quadOp (nonChaoticCubic a))^[n] x)` converges to $s_4(a)$ unconditionally (even when $x_0 = 0$).
-/
theorem tendsto_iterate_quadOp_simplexM3_of_one_pos {a : ℝ} (ha : a ∈ Ioo 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexM3 a) (hx1 : 0 < x 1) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) := by
  let V := quadOp (nonChaoticCubic a)
  let c : ℝ := (a ^ 2 - 3 * a + 9) / (3 * a)
  have hd : 0 < a ^ 2 - 3 * a + 9 := by nlinarith [sq_nonneg (a - 3 / 2)]
  have hc_pos : 0 < c := div_pos hd (mul_pos (by norm_num) ha.1)
  have hx_mem : ∀ n : ℕ, V^[n] x ∈ simplexM3 a := fun n ↦ (mapsTo_quadOp_simplexM3 ha).iterate n hx
  have ht_eq : ∀ n : ℕ, c * ((V^[n] x) 1) = (logisticMap 3)^[n] (c * x 1) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn := hx_mem n
      have hsum : (V^[n] x) 0 + (V^[n] x) 1 + (V^[n] x) 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hn.1
      have hz : (V^[n] x) 2 = ((3 - a) / a) * (V^[n] x) 1 := hn.2.2
      have hx0 : (V^[n] x) 0 = 1 - (3 / a) * (V^[n] x) 1 := by
        have h1 : (V^[n] x) 1 + (V^[n] x) 2 = (3 / a) * (V^[n] x) 1 := by
          rw [hz]; field_simp [ha.1.ne']; ring
        linarith
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; dsimp only [V]
      rw [quadOp_nonChaoticCubic_one_apply, hx0, hz, ← ih, logisticMap_apply]
      dsimp [c]; field_simp [ha.1.ne']; ring
  have ht_tend : Tendsto (fun n ↦ c * ((V^[n] x) 1)) atTop (nhds (2 / 3)) := by
    simpa [ht_eq] using tendsto_iterate_logisticMap_three_of_mem_Ioo
      (simplexM3_rescaled_mem_Ioo ha hx hx1)
  have hy_tend : Tendsto (fun n ↦ (V^[n] x) 1) atTop (nhds ((fixedPtS4 a) 1)) := by
    rw [show (fun n ↦ (V^[n] x) 1) = fun n ↦ c⁻¹ * (c * ((V^[n] x) 1)) from funext fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]]
    convert tendsto_const_nhds.mul ht_tend using 2
    simp only [fixedPtS4_apply, Fin.isValue, one_ne_zero, ↓reduceIte, c]
    field_simp [ha.1.ne', hd.ne']
  have hz_tend : Tendsto (fun n ↦ (V^[n] x) 2) atTop (nhds ((fixedPtS4 a) 2)) := by
    rw [show (fun n ↦ (V^[n] x) 2) = fun n ↦ ((3 - a) / a) * ((V^[n] x) 1) from
      funext fun n ↦ (hx_mem n).2.2]
    convert tendsto_const_nhds.mul hy_tend using 2
    simp only [fixedPtS4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [ha.1.ne', hd.ne']
  have hx0_tend : Tendsto (fun n ↦ (V^[n] x) 0) atTop (nhds ((fixedPtS4 a) 0)) := by
    rw [show (fun n ↦ (V^[n] x) 0) = fun n ↦ 1 - (V^[n] x) 1 - (V^[n] x) 2 from funext fun n ↦ by
      have hsum : (V^[n] x) 0 + (V^[n] x) 1 + (V^[n] x) 2 = 1 := by
        simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet (hx_mem n).1
      linarith]
    convert (tendsto_const_nhds.sub hy_tend).sub hz_tend using 2
    rw [fixedPtS4_apply, fixedPtS4_apply, fixedPtS4_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    rw [show a ^ 2 - 3 * a + 9 = (a - 3 / 2) ^ 2 + 27 / 4 by ring]; field_simp; ring
  rw [tendsto_pi_nhds]; intro i; fin_cases i <;> assumption

/-- Coordinate ratio function $P(y, z) = z / y$ on $\mathbb{R}^2$. -/
noncomputable def ratioP (p : ℝ × ℝ) : ℝ := p.2 / p.1
/-- Definitional unfolding of `ratioP`. -/
theorem ratioP_def : ratioP = fun p : ℝ × ℝ ↦ p.2 / p.1 := rfl
/-- Pointwise evaluation of `ratioP`. -/
@[simp, grind =] theorem ratioP_apply (p : ℝ × ℝ) : ratioP p = p.2 / p.1 := rfl
/-- Positivity of both planar coordinates is preserved along forward iterates of
`reducedPlanarOp a` for every $a \in (0, 3)$. -/
theorem iterate_reducedPlanarOp_pos_of_pos {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ}
    (hp : p ∈ twoDimTriangle) (hy : 0 < p.1) (hz : 0 < p.2) (n : ℕ) :
    0 < ((reducedPlanarOp a)^[n] p).1 ∧ 0 < ((reducedPlanarOp a)^[n] p).2 := by
  induction n with
  | zero => exact ⟨hy, hz⟩
  | succ n ih =>
    have hn := (mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩).iterate n hp
    have hx : 0 ≤ 1 - ((reducedPlanarOp a)^[n] p).1 - ((reducedPlanarOp a)^[n] p).2 := by
      linarith [(mem_twoDimTriangle_iff.mp hn).2.2]
    rw [Function.iterate_succ_apply', reducedPlanarOp_apply]
    have h1 : 3 - 3 * ((reducedPlanarOp a)^[n] p).1 + (a - 3) * ((reducedPlanarOp a)^[n] p).2 =
        3 * (1 - ((reducedPlanarOp a)^[n] p).1 - ((reducedPlanarOp a)^[n] p).2) +
          a * ((reducedPlanarOp a)^[n] p).2 := by ring
    have h2 : 3 - a * ((reducedPlanarOp a)^[n] p).1 - 3 * ((reducedPlanarOp a)^[n] p).2 =
        3 * (1 - ((reducedPlanarOp a)^[n] p).1 - ((reducedPlanarOp a)^[n] p).2) +
          (3 - a) * ((reducedPlanarOp a)^[n] p).1 := by ring
    rw [h1, h2]
    exact ⟨mul_pos ih.1 (by nlinarith [ha.1, ih.2]),
      mul_pos ih.2 (by nlinarith [sub_pos.mpr ha.2, ih.1])⟩

private lemma ratioP_succ_sub (a : ℝ) (p : ℝ × ℝ) (n : ℕ)
    (hy' : ((reducedPlanarOp a)^[n + 1] p).1 ≠ 0) (hy : ((reducedPlanarOp a)^[n] p).1 ≠ 0) :
    ratioP ((reducedPlanarOp a)^[n + 1] p) - ratioP ((reducedPlanarOp a)^[n] p) =
      (((reducedPlanarOp a)^[n] p).2 * ((3 - a) * ((reducedPlanarOp a)^[n] p).1 -
        a * ((reducedPlanarOp a)^[n] p).2)) / (((reducedPlanarOp a)^[n] p).1 *
          (3 - 3 * ((reducedPlanarOp a)^[n] p).1 +
            (a - 3) * ((reducedPlanarOp a)^[n] p).2)) := by
  rw [Function.iterate_succ_apply'] at hy' ⊢
  set q := (reducedPlanarOp a)^[n] p
  rw [ratioP_apply, ratioP_apply, reducedPlanarOp_apply]
  have hden : 3 - 3 * q.1 + (a - 3) * q.2 ≠ 0 :=
    fun h0 ↦ hy' (by rw [reducedPlanarOp_apply, h0, mul_zero])
  have hden' : q.1 * (3 - 3 * q.1 + (a - 3) * q.2) ≠ 0 := mul_ne_zero hy hden
  rw [div_sub_div _ _ hden' hy, div_eq_div_iff (mul_ne_zero hden' hy) hden']; ring

/-- On $M_4(a)$ with $y_0 > 0, z_0 > 0$, the ratio sequence $n \mapsto P(W^n(p))$ is monotone
increasing, bounded above by $(3 - a)/a$, and strictly increases at every step where
$W^n(p) \in M_4(a)$. -/
theorem monotone_ratioP_triM4 {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ} (hp : p ∈ triM4 a)
    (hy : 0 < p.1) (hz : 0 < p.2) :
    Monotone (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] p)) ∧
      (∀ n : ℕ, ratioP ((reducedPlanarOp a)^[n] p) ≤ (3 - a) / a) ∧
      (∀ n : ℕ, (reducedPlanarOp a)^[n] p ∈ triM4 a →
        ratioP ((reducedPlanarOp a)^[n] p) < ratioP ((reducedPlanarOp a)^[n + 1] p)) := by
  have hinv : ∀ n : ℕ, (reducedPlanarOp a)^[n] p ∈ triM3 a ∪ triM4 a := fun n ↦
    (mapsTo_reducedPlanarOp_triM3_union_triM4 ha).iterate n (Or.inr hp)
  have hpos := iterate_reducedPlanarOp_pos_of_pos ha hp.1 hy hz
  have hfac : ∀ n : ℕ,
      0 < 3 - 3 * ((reducedPlanarOp a)^[n] p).1 + (a - 3) * ((reducedPlanarOp a)^[n] p).2 :=
    fun n ↦ by
      have h1 := (hpos (n + 1)).1
      rw [Function.iterate_succ_apply', reducedPlanarOp_apply] at h1
      exact pos_of_mul_pos_right h1 (hpos n).1.le
  have hstep : ∀ n : ℕ,
      ratioP ((reducedPlanarOp a)^[n] p) ≤ ratioP ((reducedPlanarOp a)^[n + 1] p) := fun n ↦ by
    have hdiff := ratioP_succ_sub a p n (hpos (n + 1)).1.ne' (hpos n).1.ne'
    have hnonneg :
        0 ≤ (3 - a) * ((reducedPlanarOp a)^[n] p).1 - a * ((reducedPlanarOp a)^[n] p).2 :=
      (hinv n).elim (fun h3 ↦ ((linear_invariant_sign_iff ha.1 _).2.2.mp h3.2).ge)
        (fun h4 ↦ ((linear_invariant_sign_iff ha.1 _).1.mp h4.2).le)
    have hq :
        0 ≤ ratioP ((reducedPlanarOp a)^[n + 1] p) - ratioP ((reducedPlanarOp a)^[n] p) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (hpos n).2.le hnonneg) (mul_pos (hpos n).1 (hfac n)).le
    linarith
  refine ⟨monotone_nat_of_le_succ hstep, fun n ↦ ?_, fun n hn4 ↦ ?_⟩
  · rw [ratioP_apply, div_le_iff₀ (hpos n).1]
    exact (hinv n).elim (fun h3 ↦ h3.2.le) (fun h4 ↦ h4.2.le)
  · have hdiff := ratioP_succ_sub a p n (hpos (n + 1)).1.ne' (hpos n).1.ne'
    have hlt :
        0 < ratioP ((reducedPlanarOp a)^[n + 1] p) - ratioP ((reducedPlanarOp a)^[n] p) := by
      rw [hdiff]
      exact div_pos (mul_pos (hpos n).2 ((linear_invariant_sign_iff ha.1 _).1.mp hn4.2))
        (mul_pos (hpos n).1 (hfac n))
    linarith

/-- Whenever all coordinates stay in the open triangle ($p_k.1 + p_k.2 < 1$ for $k < n$), a
point $p \in M_4(a)$ stays in $M_4(a)$ at step $n$ and strictly increases $P_n$. -/
theorem strict_ratioP_step_triM4 {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ} (hp : p ∈ triM4 a)
    (hy : 0 < p.1) (hz : 0 < p.2) {n : ℕ}
    (hx : ∀ k < n, ((reducedPlanarOp a)^[k] p).1 + ((reducedPlanarOp a)^[k] p).2 < 1) :
    (reducedPlanarOp a)^[n] p ∈ triM4 a ∧
      ratioP ((reducedPlanarOp a)^[n] p) < ratioP ((reducedPlanarOp a)^[n + 1] p) := by
  have hn4 : (reducedPlanarOp a)^[n] p ∈ triM4 a := by
    induction n with
    | zero => exact hp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact mapsTo_reducedPlanarOp_triM4_of_sum_lt_one ha
        (ih fun k hk ↦ hx k (Nat.lt_succ_of_lt hk)) (hx m (Nat.lt_succ_self m))
  exact ⟨hn4, (monotone_ratioP_triM4 ha hp hy hz).2.2 n hn4⟩

/-- On $M_4(a)$ with $y_0 > 0, z_0 > 0$, $P(W^n(p)) \to (3 - a)/a$ as $n \to \infty$. -/
theorem tendsto_ratioP_triM4 {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ} (hp : p ∈ triM4 a)
    (hy : 0 < p.1) (hz : 0 < p.2) :
    Tendsto (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] p)) atTop (nhds ((3 - a) / a)) := by
  obtain ⟨hmono, hbdd_all, _⟩ := monotone_ratioP_triM4 ha hp hy hz
  have hpos := iterate_reducedPlanarOp_pos_of_pos ha hp.1 hy hz
  have htri : ∀ n : ℕ, (reducedPlanarOp a)^[n] p ∈ twoDimTriangle := fun n ↦
    (mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩).iterate n hp.1
  let Pseq : ℕ → ℝ := fun n ↦ ratioP ((reducedPlanarOp a)^[n] p)
  have hL : Tendsto Pseq atTop (nhds (⨆ n, Pseq n)) :=
    tendsto_atTop_ciSup hmono ⟨(3 - a) / a, Set.forall_mem_range.mpr hbdd_all⟩
  set L := ⨆ n, Pseq n
  have hL_le : L ≤ (3 - a) / a := le_of_tendsto hL (Filter.Eventually.of_forall hbdd_all)
  have hL_eq : L = (3 - a) / a := by
    by_contra hne
    have hL_lt : L < (3 - a) / a := lt_of_le_of_ne hL_le hne
    set c : ℝ := 3 - a - a * L
    have hc_pos : 0 < c := by have := (lt_div_iff₀ ha.1).mp hL_lt; dsimp [c]; linarith
    have hdiff_tend : Tendsto (fun n : ℕ ↦ Pseq (n + 1) - Pseq n) atTop (nhds 0) := by
      convert ((tendsto_add_atTop_iff_nat 1).mpr hL).sub hL using 1; rw [sub_self]
    have hy_le_diff : ∀ n : ℕ,
        ((Pseq 0 * c) / (3 + a)) * ((reducedPlanarOp a)^[n] p).1 ≤ Pseq (n + 1) - Pseq n := by
      intro n
      have hdiff := ratioP_succ_sub a p n (hpos (n + 1)).1.ne' (hpos n).1.ne'
      change Pseq (n + 1) - Pseq n = _ at hdiff
      set yn := ((reducedPlanarOp a)^[n] p).1
      set zn := ((reducedPlanarOp a)^[n] p).2
      have hxn : 0 ≤ 1 - yn - zn := by linarith [(mem_twoDimTriangle_iff.mp (htri n)).2.2]
      have hzn1 : zn ≤ 1 := by linarith [(mem_twoDimTriangle_iff.mp (htri n)).2.2, (hpos n).1]
      have hfac : 3 - 3 * yn + (a - 3) * zn = 3 * (1 - yn - zn) + a * zn := by ring
      have hden_pos : 0 < 3 - 3 * yn + (a - 3) * zn := by rw [hfac]; nlinarith [ha.1, (hpos n).2]
      have hden_le : 3 - 3 * yn + (a - 3) * zn ≤ 3 + a := by
        rw [hfac]; nlinarith [ha.1, (hpos n).1, (hpos n).2, hzn1]
      have hzn_eq : zn = Pseq n * yn := by
        change zn = ratioP ((reducedPlanarOp a)^[n] p) * yn
        rw [ratioP_apply, div_mul_cancel₀ _ (hpos n).1.ne']
      have hPn_le : Pseq n ≤ L := hmono.ge_of_tendsto hL n
      have hPn_ge : Pseq 0 ≤ Pseq n := hmono (Nat.zero_le n)
      have hlin : c * yn ≤ (3 - a) * yn - a * zn := by
        have hLe : a * (Pseq n * yn) ≤ a * (L * yn) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPn_le (hpos n).1.le) ha.1.le
        rw [hzn_eq]; dsimp [c]; linarith
      have hnum : (Pseq 0 * c) * yn ≤ zn * ((3 - a) * yn - a * zn) / yn := by
        rw [hzn_eq, show (Pseq n * yn) * ((3 - a) * yn - a * (Pseq n * yn)) / yn =
            Pseq n * ((3 - a) * yn - a * (Pseq n * yn)) from by field_simp [(hpos n).1.ne']]
        rw [mul_assoc]
        exact mul_le_mul hPn_ge (by simpa [hzn_eq] using hlin)
          (mul_nonneg hc_pos.le (hpos n).1.le) ((div_pos hz hy).le.trans hPn_ge)
      have hnum_nonneg : 0 ≤ zn * ((3 - a) * yn - a * zn) / yn :=
        div_nonneg (mul_nonneg (hpos n).2.le
          (by nlinarith [hlin, hc_pos.le, (hpos n).1.le])) (hpos n).1.le
      rw [hdiff]
      calc ((Pseq 0 * c) / (3 + a)) * yn = ((Pseq 0 * c) * yn) / (3 + a) := by ring
        _ ≤ (zn * ((3 - a) * yn - a * zn) / yn) / (3 + a) :=
          div_le_div_of_nonneg_right hnum (by linarith [ha.1])
        _ ≤ (zn * ((3 - a) * yn - a * zn) / yn) / (3 - 3 * yn + (a - 3) * zn) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
        _ = zn * ((3 - a) * yn - a * zn) / (yn * (3 - 3 * yn + (a - 3) * zn)) := by rw [div_div]
    have hcoeff_pos : 0 < (Pseq 0 * c) / (3 + a) :=
      div_pos (mul_pos (div_pos hz hy) hc_pos) (by linarith [ha.1])
    have hy_tend : Tendsto (fun n : ℕ ↦ ((reducedPlanarOp a)^[n] p).1) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdiff_tend.const_mul (((Pseq 0 * c) / (3 + a))⁻¹))
        (fun n ↦ (hpos n).1.le) (fun n ↦ ?_)
      have h1 := mul_le_mul_of_nonneg_left (hy_le_diff n) (inv_nonneg.mpr hcoeff_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul] at h1
      simpa [inv_div] using h1
    have hz_tend : Tendsto (fun n : ℕ ↦ ((reducedPlanarOp a)^[n] p).2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := (3 - a) / a)).mul hy_tend)
        (fun n ↦ (hpos n).2.le)
        (fun n ↦ (div_le_iff₀ (hpos n).1).mp (hbdd_all n))
    have hsum_tend :
        Tendsto (fun n : ℕ ↦ ((reducedPlanarOp a)^[n] p).1 + ((reducedPlanarOp a)^[n] p).2)
          atTop (nhds 0) := by simpa using hy_tend.add hz_tend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_tend (1 / 3) (by norm_num)
    have hy_mono_tail : ∀ k : ℕ,
        ((reducedPlanarOp a)^[N] p).1 ≤ ((reducedPlanarOp a)^[N + k] p).1 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk := hN (N + k) (Nat.le_add_right N k)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (by linarith [(hpos (N + k)).1, (hpos (N + k)).2])] at hk
        rw [Nat.add_succ, Function.iterate_succ_apply', reducedPlanarOp_apply]
        have hfac : 1 ≤ 3 - 3 * ((reducedPlanarOp a)^[N + k] p).1 +
            (a - 3) * ((reducedPlanarOp a)^[N + k] p).2 := by
          have h1 : 3 - 3 * ((reducedPlanarOp a)^[N + k] p).1 +
              (a - 3) * ((reducedPlanarOp a)^[N + k] p).2 =
              3 * (1 - (((reducedPlanarOp a)^[N + k] p).1 + ((reducedPlanarOp a)^[N + k] p).2)) +
                a * ((reducedPlanarOp a)^[N + k] p).2 := by ring
          rw [h1]; nlinarith [ha.1, (hpos (N + k)).2]
        exact ih.trans (le_mul_of_one_le_right (hpos (N + k)).1.le hfac)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy_tend ((reducedPlanarOp a)^[N] p).1 (hpos N).1
    have hM_lt := hM (N + M) (Nat.le_add_left M N)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hpos (N + M)).1] at hM_lt
    linarith [hy_mono_tail M]
  rwa [hL_eq] at hL

private lemma swap_mem_triM4_iff {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ} (hp : p ∈ twoDimTriangle) :
    Prod.swap p ∈ triM4 (3 - a) ↔ p ∈ triM5 a := by
  have ht := mem_twoDimTriangle_iff.mp hp
  have hts : Prod.swap p ∈ twoDimTriangle :=
    ⟨ht.2.1, ht.1, by simp only [Prod.fst_swap, Prod.snd_swap]; linarith [ht.2.2]⟩
  have ha' : 3 - a ∈ Ioo 0 3 := ⟨sub_pos.mpr ha.2, by linarith [ha.1]⟩
  simp only [mem_triM4_iff, mem_triM5_iff, hts, hp, true_and, Prod.fst_swap, Prod.snd_swap]
  rw [(linear_invariant_sign_iff ha'.1 (p.2, p.1)).1, (linear_invariant_sign_iff ha.1 p).2.1]
  have heq : (3 - (3 - a)) * p.2 - (3 - a) * p.1 = -((3 - a) * p.1 - a * p.2) := by ring
  rw [heq]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On $M_5(a)$ with $y_0 > 0, z_0 > 0$, the ratio sequence $n \mapsto P(W^n(p))$ is antitone
(strictly decreasing whenever $W^n(p) \in M_5(a)$), bounded below by $(3 - a)/a$, and converges
to $(3 - a)/a$. -/
theorem antitone_ratioP_triM5 {a : ℝ} (ha : a ∈ Ioo 0 3) {p : ℝ × ℝ} (hp : p ∈ triM5 a)
    (hy : 0 < p.1) (hz : 0 < p.2) :
    Antitone (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] p)) ∧
      (∀ n : ℕ, (3 - a) / a ≤ ratioP ((reducedPlanarOp a)^[n] p)) ∧
      (∀ n : ℕ, (reducedPlanarOp a)^[n] p ∈ triM5 a →
        ratioP ((reducedPlanarOp a)^[n + 1] p) < ratioP ((reducedPlanarOp a)^[n] p)) ∧
      Tendsto (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] p)) atTop (nhds ((3 - a) / a)) := by
  have ha' : 3 - a ∈ Ioo 0 3 := ⟨sub_pos.mpr ha.2, by linarith [ha.1]⟩
  have hps : Prod.swap p ∈ triM4 (3 - a) := (swap_mem_triM4_iff ha hp.1).mpr hp
  have hsw_pos := iterate_reducedPlanarOp_pos_of_pos ha' hps.1 hz hy
  obtain ⟨hmono, hbdd_all, hstrict⟩ := monotone_ratioP_triM4 ha' hps hz hy
  have htend := tendsto_ratioP_triM4 ha' hps hz hy
  have hinv_eq : ∀ n : ℕ,
      ratioP ((reducedPlanarOp a)^[n] p) =
        (ratioP ((reducedPlanarOp (3 - a))^[n] (Prod.swap p)))⁻¹ := fun n ↦ by
    have h1 := iterate_reducedPlanarOp_swap a n (Prod.swap p)
    rw [Prod.swap_swap] at h1
    have hfst : ((reducedPlanarOp a)^[n] p).1 =
        ((reducedPlanarOp (3 - a))^[n] (Prod.swap p)).2 := by
      simpa using congrArg Prod.snd h1
    have hsnd : ((reducedPlanarOp a)^[n] p).2 =
        ((reducedPlanarOp (3 - a))^[n] (Prod.swap p)).1 := by
      simpa using congrArg Prod.fst h1
    rw [ratioP_apply, ratioP_apply, hfst, hsnd, inv_div]
  have hrpos : ∀ n : ℕ, 0 < ratioP ((reducedPlanarOp (3 - a))^[n] (Prod.swap p)) := fun n ↦
    div_pos (hsw_pos n).2 (hsw_pos n).1
  refine ⟨antitone_nat_of_succ_le fun n ↦ ?_, fun n ↦ ?_, fun n hn5 ↦ ?_, ?_⟩
  · rw [hinv_eq n, hinv_eq (n + 1)]; exact inv_anti₀ (hrpos n) (hmono (Nat.le_succ n))
  · rw [hinv_eq n]
    have hle := hbdd_all n
    rw [show (3 - (3 - a)) / (3 - a) = a / (3 - a) by ring] at hle
    simpa [inv_div] using inv_anti₀ (hrpos n) hle
  · rw [hinv_eq n, hinv_eq (n + 1)]
    refine inv_strictAnti₀ (hrpos n) (hstrict n ?_)
    have h1 := iterate_reducedPlanarOp_swap a n (Prod.swap p)
    rw [Prod.swap_swap] at h1
    rw [show (reducedPlanarOp (3 - a))^[n] (Prod.swap p) =
      Prod.swap ((reducedPlanarOp a)^[n] p) from by rw [← h1]]
    exact (swap_mem_triM4_iff ha hn5.1).mpr hn5
  · rw [show (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] p)) =
        fun n ↦ (ratioP ((reducedPlanarOp (3 - a))^[n] (Prod.swap p)))⁻¹ from funext hinv_eq]
    have hne : (3 - (3 - a)) / (3 - a) ≠ 0 := by
      rw [show (3 - (3 - a)) / (3 - a) = a / (3 - a) by ring]
      exact div_ne_zero ha.1.ne' (sub_pos.mpr ha.2).ne'
    simpa [inv_div] using htend.inv₀ hne

/-- Nonemptiness of `discreteOmegaLimit` on $\hat M_4(a) \cup \hat M_5(a)$ (in fact for any
$x \in S^2$). -/
theorem nonempty_discreteOmegaLimit_nonChaoticCubic {a : ℝ} (ha : a ∈ Ioo 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexSet 3) :
    (discreteOmegaLimit (quadOp (nonChaoticCubic a)) x).Nonempty := by
  have hmaps := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩
  have hle : Filter.map (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop ≤
      Filter.principal (simplexSet 3) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ hmaps.iterate n hx)
  obtain ⟨w, -, hw⟩ := (isCompact_simplexSet 3).exists_mapClusterPt hle
  exact ⟨w, mem_discreteOmegaLimit_iff_mapClusterPt.mpr hw⟩

/-- For every $a \in (0, 3)$ and every $x \in \hat M_4(a) \cup \hat M_5(a)$ with $0 < x_1$ and
$0 < x_2$, every $\omega$-limit point of $V_3$ at $x$ belongs to $\hat M_3(a)$. -/
theorem discreteOmegaLimit_nonChaoticCubic_subset_simplexM3 {a : ℝ} (ha : a ∈ Ioo 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexM4 a ∪ simplexM5 a) (hx1 : 0 < x 1) (hx2 : 0 < x 2) :
    discreteOmegaLimit (quadOp (nonChaoticCubic a)) x ⊆ simplexM3 a := by
  have hxS : x ∈ simplexSet 3 := hx.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hmaps := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩
  have hproj_iter : ∀ n : ℕ,
      (((quadOp (nonChaoticCubic a))^[n] x) 1, ((quadOp (nonChaoticCubic a))^[n] x) 2) =
        (reducedPlanarOp a)^[n] (x 1, x 2) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        quadOp_nonChaoticCubic_proj_eq a (hmaps.iterate n hxS), ih]
  have hratio_tend :
      Tendsto (fun n : ℕ ↦ ratioP ((reducedPlanarOp a)^[n] (x 1, x 2))) atTop
        (nhds ((3 - a) / a)) := hx.elim
    (fun hx4 ↦ tendsto_ratioP_triM4 ha hx4.2 hx1 hx2)
    (fun hx5 ↦ (antitone_ratioP_triM5 ha hx5.2 hx1 hx2).2.2.2)
  have hpos := iterate_reducedPlanarOp_pos_of_pos ha (mem_twoDimTriangle_of_mem_simplexSet hxS)
    hx1 hx2
  let φ : (Fin 3 → ℝ) → ℝ := fun v ↦ (3 - a) * v 1 - a * v 2
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ_tend :
      Tendsto (fun n : ℕ ↦ φ ((quadOp (nonChaoticCubic a))^[n] x)) atTop (nhds 0) := by
    have hdiff : Tendsto (fun n : ℕ ↦ (3 - a) / a - ratioP ((reducedPlanarOp a)^[n] (x 1, x 2)))
        atTop (nhds 0) := by
      convert tendsto_const_nhds.sub hratio_tend using 1; rw [sub_self]
    have hprod :
        Tendsto (fun n : ℕ ↦ (a * ((reducedPlanarOp a)^[n] (x 1, x 2)).1) *
            ((3 - a) / a - ratioP ((reducedPlanarOp a)^[n] (x 1, x 2))))
          atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at hdiff ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hdiff (ε / a) (div_pos hε ha.1)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hn_dist := hN n hn
      rw [Real.dist_eq, sub_zero] at hn_dist ⊢
      have htri := (mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩).iterate n
        (mem_twoDimTriangle_of_mem_simplexSet hxS)
      have hy_le : ((reducedPlanarOp a)^[n] (x 1, x 2)).1 ≤ 1 := by
        linarith [(mem_twoDimTriangle_iff.mp htri).2.1, (mem_twoDimTriangle_iff.mp htri).2.2]
      rw [abs_mul, abs_of_nonneg (mul_nonneg ha.1.le (hpos n).1.le)]
      calc a * ((reducedPlanarOp a)^[n] (x 1, x 2)).1 *
            |(3 - a) / a - ratioP ((reducedPlanarOp a)^[n] (x 1, x 2))|
          ≤ a * 1 * |(3 - a) / a - ratioP ((reducedPlanarOp a)^[n] (x 1, x 2))| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le ha.1.le) (abs_nonneg _)
        _ < a * (ε / a) := by rw [mul_one]; exact mul_lt_mul_of_pos_left hn_dist ha.1
        _ = ε := mul_div_cancel₀ ε ha.1.ne'
    refine hprod.congr fun n ↦ ?_
    have hp := hproj_iter n
    have hp1 : ((reducedPlanarOp a)^[n] (x 1, x 2)).1 = ((quadOp (nonChaoticCubic a))^[n] x) 1 :=
      (congrArg Prod.fst hp).symm
    have hp2 : ((reducedPlanarOp a)^[n] (x 1, x 2)).2 = ((quadOp (nonChaoticCubic a))^[n] x) 2 :=
      (congrArg Prod.snd hp).symm
    have hx1_ne : ((quadOp (nonChaoticCubic a))^[n] x) 1 ≠ 0 := by
      rw [← hp1]; exact (hpos n).1.ne'
    dsimp [φ]
    rw [hp1, hp2]
    field_simp [ha.1.ne', hx1_ne]
  intro w hw
  rw [mem_discreteOmegaLimit_iff_mapClusterPt] at hw
  have hwS : w ∈ simplexSet 3 := (isClosed_simplexSet 3).mem_of_mapClusterPt hw
    (Filter.Eventually.of_forall fun n ↦ hmaps.iterate n hxS)
  have hcl : MapClusterPt (φ w) atTop (fun n ↦ φ ((quadOp (nonChaoticCubic a))^[n] x)) := by
    simpa only [MapClusterPt, Filter.map_map, Function.comp_def] using
      hw.map hφ_cont.continuousAt tendsto_map
  have hne : (nhds (φ w) ⊓ nhds (0 : ℝ)).NeBot := hcl.neBot.mono (inf_le_inf_left _ hφ_tend)
  have hφ_eq : φ w = 0 := eq_of_nhds_neBot hne
  exact ⟨hwS, mem_twoDimTriangle_of_mem_simplexSet hwS,
    (linear_invariant_sign_iff ha.1 (w 1, w 2)).2.2.mpr hφ_eq⟩

/-- On the invariant boundary edge $z = 0$ inside $\hat M_4(a)$, for every $a \in (0, 3)$, the
point $(1/2, 1/2, 0)$ satisfies $x_0 = 1/2 > 0$ yet converges to
$s_3 = (1/3, 2/3, 0) \notin \hat M_3(a)$. -/
theorem counterexample_simplexM4_edge_tendsto_fixedPtS3 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1 / 2
    x ∈ simplexM4 a ∧ 0 < x 0 ∧
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS3) ∧
      fixedPtS3 ∉ simplexM3 a := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 2 then 0 else 1 / 2
  have hxS : x ∈ simplexSet 3 := by
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_three, x]; norm_num⟩
  have hx4 : x ∈ simplexM4 a := by
    refine ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, ?_⟩
    simp only [x, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact mul_pos (div_pos (sub_pos.mpr ha.2) ha.1) (by norm_num)
  have hx2 : x ∈ simplexM2 := ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by norm_num [x]⟩
  refine ⟨hx4, by norm_num [x],
    tendsto_iterate_quadOp_simplexM2_of_one_mem_Ioo ⟨ha.1.le, ha.2.le⟩ hx2 (by norm_num [x]), ?_⟩
  intro h3; have hEq := h3.2.2; simp only [fixedPtS3_apply] at hEq; norm_num at hEq
  rcases hEq with h3a | ha0 <;> linarith [ha.1, ha.2]

/-- On the invariant boundary edge $y = 0$ inside $\hat M_5(a)$, for every $a \in (0, 3)$, the
point $(1/2, 0, 1/2)$ satisfies $x_0 = 1/2 > 0$ yet converges to
$s_2 = (1/3, 0, 2/3) \notin \hat M_3(a)$. -/
theorem counterexample_simplexM5_edge_tendsto_fixedPtS2 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1 / 2
    x ∈ simplexM5 a ∧ 0 < x 0 ∧
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds fixedPtS2) ∧
      fixedPtS2 ∉ simplexM3 a := by
  let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 0 else 1 / 2
  have hxS : x ∈ simplexSet 3 := by
    rw [mem_simplexSet_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_three, x]; norm_num⟩
  have hx5 : x ∈ simplexM5 a := ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by norm_num [x]⟩
  have hx1 : x ∈ simplexM1 := ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by norm_num [x]⟩
  refine ⟨hx5, by norm_num [x],
    tendsto_iterate_quadOp_simplexM1_of_two_mem_Ioo ⟨ha.1.le, ha.2.le⟩ hx1 (by norm_num [x]), ?_⟩
  intro h3; have hEq := h3.2.2; simp only [fixedPtS2_apply] at hEq; norm_num at hEq

end TrajectoryConvergenceAndOmegaLimit

/-! ### Section 4.2 Conjecture and unconditional non-chaoticity -/

section ConjectureAndNonChaoticity

/-- Convergence predicate stating that every point in $\hat M_4(a) \cup \hat M_5(a)$ converges
under `quadOp (nonChaoticCubic a)` to $s_4(a)$. -/
def section42Conjecture (a : ℝ) : Prop :=
  ∀ x ∈ simplexM4 a ∪ simplexM5 a,
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a))
/-- Definitional unfolding of `section42Conjecture`. -/
theorem section42Conjecture_def (a : ℝ) : section42Conjecture a =
    ∀ x ∈ simplexM4 a ∪ simplexM5 a,
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) := rfl
/-- Logical characterization of `section42Conjecture`. -/
@[simp, grind =] theorem section42Conjecture_iff {a : ℝ} : section42Conjecture a ↔
    ∀ x ∈ simplexM4 a ∪ simplexM5 a,
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) :=
  Iff.rfl
/-- Restricted interior convergence conjecture: every point in $\hat M_4(a) \cup \hat M_5(a)$
with $0 < x_1$ and $0 < x_2$ (excluding the invariant boundary edges $\hat M_1, \hat M_2$)
converges under `quadOp (nonChaoticCubic a)` to $s_4(a)$. -/
def section42InteriorConjecture (a : ℝ) : Prop :=
  ∀ x ∈ simplexM4 a ∪ simplexM5 a, 0 < x 1 → 0 < x 2 →
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a))
/-- Definitional unfolding of `section42InteriorConjecture`. -/
theorem section42InteriorConjecture_def (a : ℝ) : section42InteriorConjecture a =
    ∀ x ∈ simplexM4 a ∪ simplexM5 a, 0 < x 1 → 0 < x 2 →
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) := rfl
/-- Logical characterization of `section42InteriorConjecture`. -/
@[simp, grind =] theorem section42InteriorConjecture_iff {a : ℝ} : section42InteriorConjecture a ↔
    ∀ x ∈ simplexM4 a ∪ simplexM5 a, 0 < x 1 → 0 < x 2 →
      Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) :=
  Iff.rfl
/-- Refutation of `section42Conjecture a` for every $a \in (0, 3)$, witnessed by
$(1/2, 1/2, 0) \in \hat M_4(a)$ (which converges to $s_3 \ne s_4(a)$). -/
theorem not_section42Conjecture {a : ℝ} (ha : a ∈ Ioo 0 3) : ¬ section42Conjecture a := by
  intro hconj
  obtain ⟨hx4, -, htend, hnot3⟩ := counterexample_simplexM4_edge_tendsto_fixedPtS3 ha
  have heq : fixedPtS3 = fixedPtS4 a := tendsto_nhds_unique htend (hconj _ (Or.inl hx4))
  have hmem : fixedPtS4 a ∈ simplexM3 a := by
    refine ⟨fixedPtS4_mem_simplexSet ⟨ha.1.le, ha.2.le⟩,
      triS4_mem_twoDimTriangle ⟨ha.1.le, ha.2.le⟩, ?_⟩
    simp only [fixedPtS4_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    field_simp [ha.1.ne']
  exact hnot3 (heq ▸ hmem)

/-- On the $x_0 = 0$ boundary ($y_0 + z_0 = 1$) inside $\hat M_4(a) \cup \hat M_5(a)$ with
$0 < x_1$ and $0 < x_2$, one step enters $\hat M_3(a)$ with positive second coordinate, so
$V_3^n(x) \to s_4(a)$ unconditionally for $a \in (0, 3)$. -/
theorem tendsto_fixedPtS4_of_mem_simplexM4_union_M5_of_zero_eq_zero {a : ℝ} (ha : a ∈ Ioo 0 3)
    {x : Fin 3 → ℝ} (hx : x ∈ simplexM4 a ∪ simplexM5 a) (hx0 : x 0 = 0)
    (hx1 : 0 < x 1) (hx2 : 0 < x 2) :
    Tendsto (fun n : ℕ ↦ (quadOp (nonChaoticCubic a))^[n] x) atTop (nhds (fixedPtS4 a)) := by
  have hxS : x ∈ simplexSet 3 := hx.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hsum : x 0 + x 1 + x 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet hxS
  have hstep1_mem : quadOp (nonChaoticCubic a) x ∈ simplexM3 a := by
    have hxS' := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩ hxS
    refine ⟨hxS', mem_twoDimTriangle_of_mem_simplexSet hxS', ?_⟩
    have hproj := quadOp_nonChaoticCubic_proj_eq a hxS
    have hlin := reducedPlanarOp_linear_invariant_eq a (x 1, x 2)
    rw [show (1 - x 1 - x 2 : ℝ) = 0 by linarith, mul_zero, zero_mul] at hlin
    rw [(Prod.ext_iff.mp hproj).1, (Prod.ext_iff.mp hproj).2]
    exact (linear_invariant_sign_iff ha.1 _).2.2.mpr hlin
  have hstep1_pos : 0 < quadOp (nonChaoticCubic a) x 1 := by
    rw [quadOp_nonChaoticCubic_one_apply, hx0, mul_zero, zero_mul, zero_add]
    exact mul_pos (mul_pos ha.1 hx1) hx2
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (tendsto_iterate_quadOp_simplexM3_of_one_pos ha hstep1_mem hstep1_pos).congr fun n ↦ ?_
  rw [Function.iterate_succ_apply]

private lemma not_isTopologicallyTransitive_of_disjoint_invariant {X : Type*} [TopologicalSpace X]
    {f : X → X} {U V A : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V)
    (hVne : V.Nonempty) (hUA : U ⊆ A) (hA : Set.MapsTo f A A) (hdisj : Disjoint A V) :
    ¬ IsTopologicallyTransitive f := by
  rw [isTopologicallyTransitive_iff]
  intro htrans
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hxV⟩ := htrans U V hU hUne hV hVne
  exact Set.disjoint_left.mp hdisj (hA.iterate n (hUA hxU)) hxV

/-- Unconditional non-transitivity of the reduced planar operator $W$ on `twoDimTriangle` for
every $a \in (0, 3)$. -/
theorem not_isTopologicallyTransitive_reducedPlanarOp_triangle {a : ℝ} (ha : a ∈ Ioo 0 3) :
    ¬ IsTopologicallyTransitive
        ((mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩).restrict
          (reducedPlanarOp a) twoDimTriangle twoDimTriangle) := by
  let W := (mapsTo_reducedPlanarOp_twoDimTriangle ⟨ha.1.le, ha.2.le⟩).restrict
    (reducedPlanarOp a) twoDimTriangle twoDimTriangle
  let U : Set ↥twoDimTriangle := {p | a * p.1.2 < (3 - a) * p.1.1}
  let V : Set ↥twoDimTriangle := {p | (3 - a) * p.1.1 < a * p.1.2}
  let A : Set ↥twoDimTriangle := {p | a * p.1.2 ≤ (3 - a) * p.1.1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
      (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  have hUne : U.Nonempty := ⟨⟨triS3, triS3_mem_twoDimTriangle⟩, by
    change a * triS3.2 < (3 - a) * triS3.1
    rw [triS3_fst, triS3_snd, mul_zero]
    exact mul_pos (sub_pos.mpr ha.2) (by norm_num)⟩
  have hVne : V.Nonempty := ⟨⟨triS2, triS2_mem_twoDimTriangle⟩, by
    change (3 - a) * triS2.1 < a * triS2.2
    rw [triS2_fst, triS2_snd, mul_zero]
    exact mul_pos ha.1 (by norm_num)⟩
  have hA : Set.MapsTo W A A := fun p hp ↦ by
    have hnonneg : 0 ≤ (3 - a) * p.1.1 - a * p.1.2 := sub_nonneg.mpr hp
    have hx : 0 ≤ 1 - p.1.1 - p.1.2 := by linarith [(mem_twoDimTriangle_iff.mp p.2).2.2]
    change a * (reducedPlanarOp a p.1).2 ≤ (3 - a) * (reducedPlanarOp a p.1).1
    have hinv := reducedPlanarOp_linear_invariant_eq a p.1
    have hinv_nonneg :
        0 ≤ (3 - a) * (reducedPlanarOp a p.1).1 - a * (reducedPlanarOp a p.1).2 := by
      rw [hinv]; positivity
    linarith
  have hdisj : Disjoint A V := Set.disjoint_left.mpr fun p hpA hpV ↦ by
    change a * p.1.2 ≤ (3 - a) * p.1.1 at hpA; change (3 - a) * p.1.1 < a * p.1.2 at hpV
    linarith
  exact not_isTopologicallyTransitive_of_disjoint_invariant hU_open hUne hV_open hVne
    (fun _ (hp : a * _ < (3 - a) * _) ↦ (hp.le : a * _ ≤ (3 - a) * _)) hA hdisj

/-- For every $a \in (0, 3)$, `quadOp (nonChaoticCubic a)` is not Devaney chaotic on
`simplexSet 3`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexSet {a : ℝ} (ha : a ∈ Ioo 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) (simplexSet 3) := by
  intro hdev
  have hmaps := mapsTo_quadOp_nonChaoticCubic ⟨ha.1.le, ha.2.le⟩
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps] at hdev
  have hconj := isTopologicalConjugacy_simplexThreeHomeomorphTriangle ⟨ha.1.le, ha.2.le⟩
  exact not_isTopologicallyTransitive_reducedPlanarOp_triangle ha
    (hconj.isTopologicallyTransitive_iff.mp hdev.isTopologicallyTransitive)

private lemma not_isTopologicallyTransitive_logisticThree_Icc {c : ℝ} (hc : 3 / 4 ≤ c)
    (hmaps : Set.MapsTo (logisticMap 3) (Icc 0 c) (Icc 0 c)) :
    ¬ IsTopologicallyTransitive (hmaps.restrict (logisticMap 3) (Icc 0 c) (Icc 0 c)) := by
  let f := hmaps.restrict (logisticMap 3) (Icc 0 c) (Icc 0 c)
  let U : Set ↥(Icc (0 : ℝ) c) := {t | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 3 / 4}
  let V : Set ↥(Icc (0 : ℝ) c) := {t | (t : ℝ) < 1 / 4}
  let A : Set ↥(Icc (0 : ℝ) c) := {t | 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hV_open : IsOpen V := isOpen_lt continuous_subtype_val continuous_const
  have hUne : U.Nonempty := ⟨⟨1 / 2, by norm_num, by linarith⟩, by norm_num [U]⟩
  have hVne : V.Nonempty := ⟨⟨0, le_rfl, by linarith⟩, by norm_num [V]⟩
  have hA : Set.MapsTo f A A := fun t ht ↦ by
    change 1 / 3 ≤ logisticMap 3 (t : ℝ) ∧ logisticMap 3 (t : ℝ) ≤ 3 / 4
    rw [logisticMap_apply]
    have hdist : ((t : ℝ) - 1 / 2) ^ 2 ≤ 1 / 16 := by nlinarith [ht.1, ht.2]
    exact ⟨by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)], by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]⟩
  have hdisj : Disjoint A V := Set.disjoint_left.mpr fun t htA htV ↦ by
    change 1 / 3 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3 / 4 at htA; change (t : ℝ) < 1 / 4 at htV; linarith
  exact not_isTopologicallyTransitive_of_disjoint_invariant hU_open hUne hV_open hVne
    (fun t (ht : 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 3 / 4) ↦ show t ∈ A from ⟨ht.1.le, ht.2.le⟩)
    hA hdisj

/-- Non-chaoticity on $\hat M_1$: for every $a \in [0, 3]$, $V_3$ is NOT Devaney chaotic on
`simplexM1`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM1 {a : ℝ} (ha : a ∈ Icc 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) simplexM1 := by
  intro hdev
  have hmaps := mapsTo_quadOp_simplexM1 ha
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps] at hdev
  have hL : Set.MapsTo (logisticMap 3) (Icc 0 1) (Icc 0 1) :=
    mapsTo_logisticMap_unitInterval (by norm_num) (by norm_num)
  let e : ↥simplexM1 ≃ₜ ↥(Icc (0 : ℝ) 1) :=
    { toFun x := ⟨x.1 2, (mem_twoDimTriangle_iff.mp x.2.2.1).2.1, by
        have ht := mem_twoDimTriangle_iff.mp x.2.2.1
        linarith [ht.1, ht.2.2]⟩
      invFun t := ⟨fun i : Fin 3 ↦ if i = 0 then 1 - t.1 else if i = 1 then 0 else t.1, by
        have hxS : (fun i : Fin 3 ↦ if i = 0 then 1 - t.1 else if i = 1 then 0 else t.1) ∈
            simplexSet 3 := by
          rw [mem_simplexSet_iff]
          exact ⟨fun i ↦ by fin_cases i <;> simp <;> linarith [t.2.1, t.2.2],
            by simp [Fin.sum_univ_three]⟩
        exact ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, by simp⟩⟩
      left_inv x := by
        ext i
        have hy : x.1 1 = 0 := x.2.2.2
        have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
          simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet x.2.1
        fin_cases i
        · simp; linarith
        · simp [hy]
        · simp
      right_inv t := by ext; simp
      continuous_toFun :=
        Continuous.subtype_mk ((continuous_apply 2).comp continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        fin_cases i <;> dsimp <;> fun_prop }
  have he : e.IsTopologicalConjugacy
      (hmaps.restrict (quadOp (nonChaoticCubic a)) simplexM1 simplexM1)
      (hL.restrict (logisticMap 3) (Icc 0 1) (Icc 0 1)) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro x; ext
    have hy : x.1 1 = 0 := x.2.2.2
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet x.2.1
    have hx0 : x.1 0 = 1 - x.1 2 := by linarith
    change quadOp (nonChaoticCubic a) x.1 2 = logisticMap 3 (x.1 2)
    rw [quadOp_nonChaoticCubic_two_apply, hy, hx0, logisticMap_apply]; ring
  exact not_isTopologicallyTransitive_logisticThree_Icc (by norm_num) hL
    (he.isTopologicallyTransitive_iff.mp hdev.isTopologicallyTransitive)

private lemma not_isDevaneyChaoticOn_swap_of {a : ℝ} {S₁ S₂ : Set (Fin 3 → ℝ)}
    (hS₁ : Set.MapsTo (quadOp (nonChaoticCubic a)) S₁ S₁)
    (hS₂ : Set.MapsTo (quadOp (nonChaoticCubic (3 - a))) S₂ S₂)
    (h12 : ∀ x ∈ S₁, x ∘ Equiv.swap (1 : Fin 3) 2 ∈ S₂)
    (h21 : ∀ y ∈ S₂, y ∘ Equiv.swap (1 : Fin 3) 2 ∈ S₁)
    (hnot : ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic (3 - a))) S₂) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) S₁ := by
  intro hdev
  let e : ↥S₁ ≃ₜ ↥S₂ :=
    { toFun x := ⟨x.1 ∘ Equiv.swap (1 : Fin 3) 2, h12 x.1 x.2⟩
      invFun y := ⟨y.1 ∘ Equiv.swap (1 : Fin 3) 2, h21 y.1 y.2⟩
      left_inv x := by ext i; simp [Function.comp_apply]
      right_inv y := by ext i; simp [Function.comp_apply]
      continuous_toFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ (continuous_apply (Equiv.swap (1 : Fin 3) 2 i)).comp
          (continuous_subtype_val (p := fun x : Fin 3 → ℝ ↦ x ∈ S₁))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun i ↦ (continuous_apply (Equiv.swap (1 : Fin 3) 2 i)).comp
          (continuous_subtype_val (p := fun x : Fin 3 → ℝ ↦ x ∈ S₂))) _ }
  have he : e.IsTopologicalConjugacy
      (hS₁.restrict (quadOp (nonChaoticCubic a)) S₁ S₁)
      (hS₂.restrict (quadOp (nonChaoticCubic (3 - a))) S₂ S₂) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro x; ext i
    have hsw := quadOp_nonChaoticCubic_swap_apply (3 - a) x.1
    rw [show 3 - (3 - a) = a by ring] at hsw
    have hj := congrFun hsw (Equiv.swap (1 : Fin 3) 2 i)
    have hinvol : Equiv.swap (1 : Fin 3) 2 (Equiv.swap (1 : Fin 3) 2 i) = i := by
      fin_cases i <;> decide
    dsimp only [Function.comp_apply] at hj; rw [hinvol] at hj; exact hj.symm
  exact hnot ((isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy hS₁ hS₂ he).mp hdev)

/-- Non-chaoticity on $\hat M_2$: for every $a \in [0, 3]$, $V_3$ is NOT Devaney chaotic on
`simplexM2`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM2 {a : ℝ} (ha : a ∈ Icc 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) simplexM2 := by
  have ha' : 3 - a ∈ Icc 0 3 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have ⟨_, h1, h2⟩ := swap_fin3
  refine not_isDevaneyChaoticOn_swap_of (mapsTo_quadOp_simplexM2 ha) (mapsTo_quadOp_simplexM1 ha')
    (fun x hx ↦ ⟨mem_simplexSet_swap hx.1,
      mem_twoDimTriangle_of_mem_simplexSet (mem_simplexSet_swap hx.1),
      by simpa [Function.comp_apply, h1] using hx.2.2⟩)
    (fun y hy ↦ ⟨mem_simplexSet_swap hy.1,
      mem_twoDimTriangle_of_mem_simplexSet (mem_simplexSet_swap hy.1),
      by simpa [Function.comp_apply, h2] using hy.2.2⟩)
    (not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM1 ha')

/-- Non-chaoticity on $\hat M_3(a)$: for every $a \in (0, 3)$, $V_3$ is NOT Devaney chaotic on
`simplexM3 a`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3 {a : ℝ} (ha : a ∈ Ioo 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) (simplexM3 a) := by
  intro hdev
  have hmaps := mapsTo_quadOp_simplexM3 ha
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps] at hdev
  let d : ℝ := a ^ 2 - 3 * a + 9
  let c : ℝ := d / (3 * a)
  let b : ℝ := d / 9
  have hsq : d = (a - 3 / 2) ^ 2 + 27 / 4 := by dsimp [d]; ring
  have hd : 0 < d := by dsimp [d]; nlinarith [sq_nonneg (a - 3 / 2)]
  have hc : 0 < c := div_pos hd (mul_pos (by norm_num) ha.1)
  have hb : 3 / 4 ≤ b := by dsimp [b, d]; linarith [sq_nonneg (2 * a - 3)]
  have hL : Set.MapsTo (logisticMap 3) (Icc 0 b) (Icc 0 b) := fun t ht ↦ by
    rw [logisticMap_apply]
    have hb1 : b < 1 := by dsimp [b, d]; rw [div_lt_one (by norm_num)]; nlinarith [ha.1, ha.2]
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) (by linarith [ht.2]),
      by nlinarith [sq_nonneg (t - 1 / 2), hb]⟩
  let e : ↥(simplexM3 a) ≃ₜ ↥(Icc (0 : ℝ) b) :=
    { toFun x := ⟨c * x.1 1, mul_nonneg hc.le (mem_twoDimTriangle_iff.mp x.2.2.1).1, by
        have hsum : x.1 1 + x.1 2 ≤ 1 := (mem_twoDimTriangle_iff.mp x.2.2.1).2.2
        have hz : x.1 2 = ((3 - a) / a) * x.1 1 := x.2.2.2
        have hy_le : x.1 1 ≤ a / 3 := by
          have h1 : (3 / a) * x.1 1 ≤ 1 := by
            calc (3 / a) * x.1 1 = x.1 1 + ((3 - a) / a) * x.1 1 := by field_simp [ha.1.ne']; ring
              _ = x.1 1 + x.1 2 := by rw [hz]
              _ ≤ 1 := hsum
          calc x.1 1 = (a / 3) * ((3 / a) * x.1 1) := by field_simp [ha.1.ne']
            _ ≤ (a / 3) * 1 := mul_le_mul_of_nonneg_left h1 (div_nonneg ha.1.le (by norm_num))
            _ = a / 3 := mul_one _
        calc c * x.1 1 ≤ c * (a / 3) := mul_le_mul_of_nonneg_left hy_le hc.le
          _ = b := by dsimp [c, b]; rw [hsq]; field_simp [ha.1.ne']; ring⟩
      invFun t :=
        ⟨fun i : Fin 3 ↦
            if i = 0 then 1 - (9 / d) * t.1
            else if i = 1 then (3 * a / d) * t.1
            else (3 * (3 - a) / d) * t.1, by
          have hxS :
              (fun i : Fin 3 ↦
                if i = 0 then 1 - (9 / d) * t.1
                else if i = 1 then (3 * a / d) * t.1
                else (3 * (3 - a) / d) * t.1) ∈ simplexSet 3 := by
            rw [mem_simplexSet_iff]
            refine ⟨fun i ↦ ?_, ?_⟩
            · fin_cases i <;> dsimp
              · have h1 : (9 / d) * t.1 ≤ 1 := by
                  calc (9 / d) * t.1 ≤ (9 / d) * b :=
                        mul_le_mul_of_nonneg_left t.2.2 (div_nonneg (by norm_num) hd.le)
                    _ = 1 := by dsimp [b]; rw [hsq]; field_simp
                linarith
              · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) ha.1.le) hd.le) t.2.1
              · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha.2.le))
                  hd.le) t.2.1
            · simp only [Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq]
              rw [hsq]; field_simp; ring
          refine ⟨hxS, mem_twoDimTriangle_of_mem_simplexSet hxS, ?_⟩
          simp only [Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
          rw [hsq]; field_simp [ha.1.ne']⟩
      left_inv x := by
        ext i
        have hz : x.1 2 = ((3 - a) / a) * x.1 1 := x.2.2.2
        have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
          simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet x.2.1
        have hx0 : x.1 0 = 1 - (3 / a) * x.1 1 := by
          have h1 : x.1 1 + x.1 2 = (3 / a) * x.1 1 := by rw [hz]; field_simp [ha.1.ne']; ring
          linarith
        fin_cases i <;> dsimp <;> dsimp [c]
        · rw [hx0, hsq]; field_simp [ha.1.ne']; ring
        · rw [hsq]; field_simp [ha.1.ne']
        · rw [hz, hsq]; field_simp [ha.1.ne']
      right_inv t := by ext; dsimp [c]; rw [hsq]; field_simp [ha.1.ne']
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        fin_cases i <;> dsimp <;> fun_prop }
  have he : e.IsTopologicalConjugacy
      (hmaps.restrict (quadOp (nonChaoticCubic a)) (simplexM3 a) (simplexM3 a))
      (hL.restrict (logisticMap 3) (Icc 0 b) (Icc 0 b)) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro x; ext
    have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_eq_one_of_mem_simplexSet x.2.1
    have hz : x.1 2 = ((3 - a) / a) * x.1 1 := x.2.2.2
    have hx0 : x.1 0 = 1 - (3 / a) * x.1 1 := by
      have h1 : x.1 1 + x.1 2 = (3 / a) * x.1 1 := by rw [hz]; field_simp [ha.1.ne']; ring
      linarith
    change c * quadOp (nonChaoticCubic a) x.1 1 = logisticMap 3 (c * x.1 1)
    rw [quadOp_nonChaoticCubic_one_apply, hx0, hz, logisticMap_apply]
    dsimp [c]; rw [hsq]; field_simp [ha.1.ne']; ring
  exact not_isTopologicallyTransitive_logisticThree_Icc hb hL
    (he.isTopologicallyTransitive_iff.mp hdev.isTopologicallyTransitive)

/-- Non-chaoticity on $\hat M_3(a) \cup \hat M_4(a)$: for every $a \in (0, 3)$, $V_3$ is NOT
Devaney chaotic on `simplexM3 a ∪ simplexM4 a`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3_union_M4 {a : ℝ}
    (ha : a ∈ Ioo 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) (simplexM3 a ∪ simplexM4 a) := by
  intro hdev
  have hmaps := mapsTo_quadOp_simplexM3_union_simplexM4 ha
  rw [isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps] at hdev
  let f := hmaps.restrict (quadOp (nonChaoticCubic a))
    (simplexM3 a ∪ simplexM4 a) (simplexM3 a ∪ simplexM4 a)
  let r : ℝ := (3 - a) / (2 * a)
  have hr_pos : 0 < r := div_pos (sub_pos.mpr ha.2) (mul_pos (by norm_num) ha.1)
  have hr_lt : r < (3 - a) / a := by
    dsimp [r]; rw [div_lt_div_iff₀ (mul_pos (by norm_num) ha.1) ha.1]
    nlinarith [sub_pos.mpr ha.2, ha.1]
  let U : Set ↥(simplexM3 a ∪ simplexM4 a) := {x | r * x.1 1 < x.1 2}
  let V : Set ↥(simplexM3 a ∪ simplexM4 a) := {x | x.1 2 < r * x.1 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
      ((continuous_apply 2).comp continuous_subtype_val)
  have hV_open : IsOpen V :=
    isOpen_lt ((continuous_apply 2).comp continuous_subtype_val)
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
  have hUne : U.Nonempty := by
    have hs4_mem : fixedPtS4 a ∈ simplexM3 a ∪ simplexM4 a := by
      refine Or.inl ⟨fixedPtS4_mem_simplexSet ⟨ha.1.le, ha.2.le⟩,
        triS4_mem_twoDimTriangle ⟨ha.1.le, ha.2.le⟩, ?_⟩
      simp only [fixedPtS4_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
      field_simp [ha.1.ne']
    refine ⟨⟨fixedPtS4 a, hs4_mem⟩, ?_⟩
    change r * fixedPtS4 a 1 < fixedPtS4 a 2
    simp only [fixedPtS4_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    have hd : 0 < a ^ 2 - 3 * a + 9 := by nlinarith [sq_nonneg (a - 3 / 2)]
    calc r * ((2 * a) / (a ^ 2 - 3 * a + 9))
        < ((3 - a) / a) * ((2 * a) / (a ^ 2 - 3 * a + 9)) :=
          mul_lt_mul_of_pos_right hr_lt (div_pos (mul_pos (by norm_num) ha.1) hd)
      _ = (2 * (3 - a)) / (a ^ 2 - 3 * a + 9) := by field_simp [ha.1.ne']
  have hVne : V.Nonempty := by
    have hs3_mem : fixedPtS3 ∈ simplexM3 a ∪ simplexM4 a := by
      refine Or.inr ⟨fixedPtS3_mem_simplexSet, triS3_mem_twoDimTriangle, ?_⟩
      simp only [fixedPtS3_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
      exact mul_pos (div_pos (sub_pos.mpr ha.2) ha.1) (by norm_num)
    refine ⟨⟨fixedPtS3, hs3_mem⟩, ?_⟩
    change fixedPtS3 2 < r * fixedPtS3 1
    simp only [fixedPtS3_apply, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.reduceEq]
    exact mul_pos hr_pos (by norm_num)
  have hU_inv : Set.MapsTo f U U := fun x hxU ↦ by
    have hx_le : x.1 2 ≤ ((3 - a) / a) * x.1 1 :=
      x.2.elim (fun h3 ↦ h3.2.2.le) (fun h4 ↦ h4.2.2.le)
    have hxS : x.1 ∈ simplexSet 3 := x.2.elim (fun h ↦ h.1) (fun h ↦ h.1)
    have hx1_nonneg : 0 ≤ x.1 1 := nonneg_of_mem_simplexSet hxS 1
    have hx2_pos : 0 < x.1 2 := lt_of_le_of_lt (mul_nonneg hr_pos.le hx1_nonneg) hxU
    have hx1_pos : 0 < x.1 1 := by
      by_contra hle
      have hx1_zero : x.1 1 = 0 := le_antisymm (not_lt.mp hle) hx1_nonneg
      rw [hx1_zero, mul_zero] at hx_le; linarith
    have hproj := quadOp_nonChaoticCubic_proj_eq a hxS
    have hy' : 0 < (reducedPlanarOp a (x.1 1, x.1 2)).1 := by
      simpa using (iterate_reducedPlanarOp_pos_of_pos ha
        (mem_twoDimTriangle_of_mem_simplexSet hxS) hx1_pos hx2_pos 1).1
    have hratio_le : ratioP (x.1 1, x.1 2) ≤ ratioP (reducedPlanarOp a (x.1 1, x.1 2)) := by
      rcases x.2 with h3 | h4
      · have h3' := mapsTo_reducedPlanarOp_triM3 ha h3.2
        rw [ratioP_apply, ratioP_apply, h3.2.2, h3'.2, mul_div_cancel_right₀ _ hx1_pos.ne',
          mul_div_cancel_right₀ _ hy'.ne']
      · exact (monotone_ratioP_triM4 ha h4.2 hx1_pos hx2_pos).1 (Nat.zero_le 1)
    have hr_lt_ratio' : r < ratioP (reducedPlanarOp a (x.1 1, x.1 2)) :=
      ((lt_div_iff₀ hx1_pos).mpr hxU).trans_le hratio_le
    change r * quadOp (nonChaoticCubic a) x.1 1 < quadOp (nonChaoticCubic a) x.1 2
    have hproj1 : quadOp (nonChaoticCubic a) x.1 1 = (reducedPlanarOp a (x.1 1, x.1 2)).1 :=
      congrArg Prod.fst hproj
    have hproj2 : quadOp (nonChaoticCubic a) x.1 2 = (reducedPlanarOp a (x.1 1, x.1 2)).2 :=
      congrArg Prod.snd hproj
    rw [hproj1, hproj2]; exact (lt_div_iff₀ hy').mp hr_lt_ratio'
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV ↦ by
    change r * x.1 1 < x.1 2 at hxU; change x.1 2 < r * x.1 1 at hxV; linarith
  exact not_isTopologicallyTransitive_of_disjoint_invariant hU_open hUne hV_open hVne
    Subset.rfl hU_inv hdisj hdev.isTopologicallyTransitive

/-- Non-chaoticity on $\hat M_3(a) \cup \hat M_5(a)$: for every $a \in (0, 3)$, $V_3$ is NOT
Devaney chaotic on `simplexM3 a ∪ simplexM5 a`. -/
theorem not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3_union_M5 {a : ℝ}
    (ha : a ∈ Ioo 0 3) :
    ¬ IsMetricDevaneyChaoticOn (quadOp (nonChaoticCubic a)) (simplexM3 a ∪ simplexM5 a) := by
  have ha' : 3 - a ∈ Ioo 0 3 := ⟨sub_pos.mpr ha.2, by linarith [ha.1]⟩
  have ⟨_, h1, h2⟩ := swap_fin3
  refine not_isDevaneyChaoticOn_swap_of
    (mapsTo_quadOp_simplexM3_union_simplexM5 ha) (mapsTo_quadOp_simplexM3_union_simplexM4 ha')
    (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    (not_isDevaneyChaoticOn_quadOp_nonChaoticCubic_simplexM3_union_M4 ha')
  · have hxS := mem_simplexSet_swap (hx.elim (fun h ↦ h.1) (fun h ↦ h.1))
    have htri := mem_twoDimTriangle_of_mem_simplexSet hxS
    have hnonpos : (3 - a) * x 1 - a * x 2 ≤ 0 := hx.elim
      (fun h3 ↦ ((linear_invariant_sign_iff ha.1 (x 1, x 2)).2.2.mp h3.2.2).le)
      (fun h5 ↦ ((linear_invariant_sign_iff ha.1 (x 1, x 2)).2.1.mp h5.2.2).le)
    have hinv : 0 ≤ (3 - (3 - a)) * (x ∘ Equiv.swap (1 : Fin 3) 2) 1 -
        (3 - a) * (x ∘ Equiv.swap (1 : Fin 3) 2) 2 := by
      simp only [Function.comp_apply, h1, h2]; linarith
    exact (eq_or_lt_of_le hinv).elim
      (fun heq ↦ Or.inl ⟨hxS, htri, (linear_invariant_sign_iff ha'.1 _).2.2.mpr heq.symm⟩)
      (fun hpos ↦ Or.inr ⟨hxS, htri, (linear_invariant_sign_iff ha'.1 _).1.mpr hpos⟩)
  · have hyS := mem_simplexSet_swap (hy.elim (fun h ↦ h.1) (fun h ↦ h.1))
    have htri := mem_twoDimTriangle_of_mem_simplexSet hyS
    have hnonneg : 0 ≤ (3 - (3 - a)) * y 1 - (3 - a) * y 2 := hy.elim
      (fun h3 ↦ ((linear_invariant_sign_iff ha'.1 (y 1, y 2)).2.2.mp h3.2.2).ge)
      (fun h4 ↦ ((linear_invariant_sign_iff ha'.1 (y 1, y 2)).1.mp h4.2.2).le)
    have hinv : (3 - a) * (y ∘ Equiv.swap (1 : Fin 3) 2) 1 -
        a * (y ∘ Equiv.swap (1 : Fin 3) 2) 2 ≤ 0 := by
      simp only [Function.comp_apply, h1, h2]; linarith
    exact (eq_or_lt_of_le hinv).elim
      (fun heq ↦ Or.inl ⟨hyS, htri, (linear_invariant_sign_iff ha.1 _).2.2.mpr heq⟩)
      (fun hneg ↦ Or.inr ⟨hyS, htri, (linear_invariant_sign_iff ha.1 _).2.1.mpr hneg⟩)

end ConjectureAndNonChaoticity

end Papers.arxiv_2106_15958
