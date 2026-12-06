module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint

/-!
# Generalized Douglas–Rachford Operators and Fixed-Point Theory

Formalization of Sections 1–3 (``, ``,
`\eqref{RRR}`, `\eqref{doubleref}`, Eq. (3.2), Eq. (3.9), lines 72–118 and 189–191) of Sean Deyo
and Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`), covering reflection
and damped reflection operators, the generalized Douglas–Rachford iteration, the tuneable
multi-double-reflector iteration $\mathrm{DR}_n[\delta]$, the Douglas–Rachford constraint error,
fixed-point and feasible-point principles, convex Hilbert-space averagedness and Fejér monotonicity,
and the Zamfirescu almost-everywhere projection uniqueness bridge.

## Main declarations

- **Reflection and Douglas–Rachford operators**:
  `Papers.arxiv_2106_05206.reflectOp`, `Papers.arxiv_2106_05206.dampedReflectOp`,
  `Papers.arxiv_2106_05206.genDouglasRachford`,
  `Papers.arxiv_2106_05206.doubleReflectStep`, `Papers.arxiv_2106_05206.doubleReflectDR`,
  `Papers.arxiv_2106_05206.constraintError`,
  `Papers.arxiv_2106_05206.dampedReflectOp_sub_proj`,
  `Papers.arxiv_2106_05206.norm_dampedReflectOp_sub_proj`,
  `Papers.arxiv_2106_05206.genDouglasRachford_eq_add_smul`,
  `Papers.arxiv_2106_05206.doubleReflectDR_one_zero`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero`.
- **Feasible-point, fixed-point, convex Hilbert, and almost-everywhere uniqueness properties**:
  `Papers.arxiv_2106_05206.doubleReflectDR_eq_self_of_isFixedPt_step`,
  `Papers.arxiv_2106_05206.doubleReflectDR_zero_eq_self_of_proj_eq`,
  `Papers.arxiv_2106_05206.doubleReflectDR_eq_self_of_eq`,
  `Papers.arxiv_2106_05206.genDouglasRachford_eq_self_of_eq`,
  `Papers.arxiv_2106_05206.genDouglasRachford_eq_self_iff_reflectOp`,
  `Papers.arxiv_2106_05206.genDouglasRachford_eq_self_iff_proj_eq`,
  `Papers.arxiv_2106_05206.genDouglasRachford_eq_self_iff_constraintError_eq_zero`,
  `Papers.arxiv_2106_05206.mem_inter_of_constraintError_eq_zero`,
  `Papers.arxiv_2106_05206.mem_inter_of_isFixedPt_genDouglasRachford`,
  `Papers.arxiv_2106_05206.lipschitzWith_one_reflectOp_of_convex`,
  `Papers.arxiv_2106_05206.lipschitzWith_one_reflectOp_comp_of_convex`,
  `Papers.arxiv_2106_05206.isAveraged_genDouglasRachford_of_convex`,
  `Papers.arxiv_2106_05206.isFejerMonotone_fixedPoints_iterate_genDouglasRachford_of_convex`,
  `Papers.arxiv_2106_05206.tendsto_constraintError_iterate_genDouglasRachford_zero`,
  `Papers.arxiv_2106_05206.ae_existsUnique_nearestPts_pair`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`):

- Section 1 & Section 2 (``, lines 72–85, `\eqref{RRR}`) and Section 3
  Eq. (3.9) (line 190): `reflectOp`, `genDouglasRachford`, `constraintError`,
  `genDouglasRachford_eq_add_smul`, `genDouglasRachford_eq_self_iff_reflectOp`,
  `genDouglasRachford_eq_self_iff_proj_eq`,
  `genDouglasRachford_eq_self_iff_constraintError_eq_zero`,
  `mem_inter_of_isFixedPt_genDouglasRachford`, `mem_inter_of_constraintError_eq_zero`,
  `lipschitzWith_one_reflectOp_of_convex`, `isAveraged_genDouglasRachford_of_convex`,
  `isFejerMonotone_fixedPoints_iterate_genDouglasRachford_of_convex`,
  `ae_existsUnique_nearestPts_pair`.
- Section 3 (``, lines 106–118, `\eqref{doubleref}`, Eq. (3.2)):
  `dampedReflectOp`, `doubleReflectStep`, `doubleReflectDR`, `dampedReflectOp_zero`,
  `dampedReflectOp_one`, `dampedReflectOp_sub_proj`, `norm_dampedReflectOp_sub_proj`,
  `doubleReflectDR_one_zero`, `doubleReflectDR_zero`,
  `doubleReflectDR_eq_self_of_isFixedPt_step`, `doubleReflectDR_zero_eq_self_of_proj_eq`,
  `doubleReflectDR_eq_self_of_eq`, `doubleReflectDR_eq_self_of_mem_inter`.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Filter Finset Function Metric Set
open scoped Topology NNReal

/-! ### Reflection, Generalized Douglas–Rachford, and Multi-Double-Reflector Operators -/

section ModuleOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pure reflection operator $R_P(x) = 2 P(x) - x$ associated with a map $P : E \to E$. -/
@[expose] def reflectOp (P : E → E) (x : E) : E := (2 : ℝ) • P x - x

/-- Definitional unfolding of `reflectOp`. -/
theorem reflectOp_def (P : E → E) : reflectOp P = fun x ↦ (2 : ℝ) • P x - x := rfl

/-- Pointwise evaluation of `reflectOp`. -/
@[grind =]
theorem reflectOp_apply (P : E → E) (x : E) : reflectOp P x = (2 : ℝ) • P x - x := rfl

/-- Pure reflection with respect to the identity operator is the identity. -/
@[simp, grind =]
theorem reflectOp_id : reflectOp (id : E → E) = id := by
  ext x; rw [reflectOp_apply, id_eq, two_smul, add_sub_cancel_right]

/-- Displacement of `reflectOp P x` from `P x`: $R_P(x) - P(x) = -(x - P(x))$. -/
theorem reflectOp_sub_proj (P : E → E) (x : E) : reflectOp P x - P x = -(x - P x) := by
  rw [reflectOp_apply, two_smul]; abel

/-- If `P x = x`, then `reflectOp P x = x`. -/
theorem reflectOp_eq_self_of_eq {P : E → E} {x : E} (hx : P x = x) : reflectOp P x = x := by
  rw [reflectOp_apply, hx, two_smul, add_sub_cancel_right]

/-- Fixed points of `reflectOp P` coincide with fixed points of `P`. -/
@[simp]
theorem reflectOp_eq_self_iff {P : E → E} {x : E} : reflectOp P x = x ↔ P x = x := by
  rw [reflectOp_apply, sub_eq_iff_eq_add, ← two_smul ℝ x, ← sub_eq_zero, ← smul_sub, smul_eq_zero]
  simp [sub_eq_zero]

/-- Parameterized (damped) reflection operator $R_P[\delta](x) = (2 - \delta) P(x) - (1 - \delta) x$
for hyperparameter $\delta \in \mathbb{R}$. -/
@[expose] def dampedReflectOp (δ : ℝ) (P : E → E) (x : E) : E :=
  (2 - δ) • P x - (1 - δ) • x

/-- Definitional unfolding of `dampedReflectOp`. -/
theorem dampedReflectOp_def (δ : ℝ) (P : E → E) :
    dampedReflectOp δ P = fun x ↦ (2 - δ) • P x - (1 - δ) • x := rfl

/-- Pointwise evaluation of `dampedReflectOp`. -/
@[grind =]
theorem dampedReflectOp_apply (δ : ℝ) (P : E → E) (x : E) :
    dampedReflectOp δ P x = (2 - δ) • P x - (1 - δ) • x := rfl

/-- At $\delta = 0$, `dampedReflectOp` recovers the pure reflection `reflectOp`. -/
@[simp, grind =]
theorem dampedReflectOp_zero (P : E → E) : dampedReflectOp 0 P = reflectOp P := by
  ext x; rw [dampedReflectOp_apply, reflectOp_apply, sub_zero, sub_zero, one_smul]

/-- At $\delta = 1$, `dampedReflectOp` recovers the operator `P` itself. -/
@[simp, grind =]
theorem dampedReflectOp_one (P : E → E) : dampedReflectOp 1 P = P := by
  ext x; rw [dampedReflectOp_apply]; norm_num

/-- Damped reflection with respect to the identity operator is the identity for every $\delta$. -/
@[simp, grind =]
theorem dampedReflectOp_id (δ : ℝ) : dampedReflectOp δ (id : E → E) = id := by
  ext x; rw [dampedReflectOp_apply, id_eq, ← sub_smul]; norm_num

/-- Affine interpolation identity $R_P[\delta](x) = (1 - \delta) R_P(x) + \delta P(x)$ expressing
`dampedReflectOp` as an affine combination of `reflectOp P` and `P`. -/
theorem dampedReflectOp_eq_affine_comb (δ : ℝ) (P : E → E) (x : E) :
    dampedReflectOp δ P x = (1 - δ) • reflectOp P x + δ • P x := by
  have hc : (1 - δ) * 2 + δ = 2 - δ := by ring
  rw [reflectOp_apply, smul_sub, smul_smul, sub_add_eq_add_sub, ← add_smul, hc,
    dampedReflectOp_apply]

/-- Displacement of `dampedReflectOp δ P x` from `P x`:
$R_P[\delta](x) - P(x) = -(1 - \delta)(x - P(x))$. -/
theorem dampedReflectOp_sub_proj (δ : ℝ) (P : E → E) (x : E) :
    dampedReflectOp δ P x - P x = -(1 - δ) • (x - P x) := by
  have h2 : (2 - δ) • P x - P x = (1 - δ) • P x := by
    nth_rw 2 [← one_smul ℝ (P x)]
    rw [← sub_smul]
    congr 1; ring
  rw [dampedReflectOp_apply, sub_right_comm, h2, ← smul_sub, neg_smul, ← smul_neg, neg_sub]

/-- If `P x = x`, then `dampedReflectOp δ P x = x` for every $\delta \in \mathbb{R}$. -/
theorem dampedReflectOp_eq_self_of_eq (δ : ℝ) {P : E → E} {x : E} (hx : P x = x) :
    dampedReflectOp δ P x = x := by
  rw [dampedReflectOp_apply, hx, ← sub_smul]; norm_num

/-- For $\delta \ne 2$, fixed points of `dampedReflectOp δ P` coincide with fixed points of `P`. -/
theorem dampedReflectOp_eq_self_iff {δ : ℝ} (hδ : δ ≠ 2) {P : E → E} {x : E} :
    dampedReflectOp δ P x = x ↔ P x = x := by
  have h2 : (2 - δ : ℝ) ≠ 0 := sub_ne_zero.mpr hδ.symm
  have hsum : x + (1 - δ) • x = (2 - δ) • x := by
    nth_rw 1 [← one_smul ℝ x]; rw [← add_smul]; congr 1; ring
  rw [dampedReflectOp_apply, sub_eq_iff_eq_add, hsum, ← sub_eq_zero, ← smul_sub, smul_eq_zero]
  simp [h2, sub_eq_zero]

/-- Generalized (relaxed) Douglas–Rachford operator
$x \mapsto (1 - \beta / 2) x + (\beta / 2) R_B(R_A(x))$. -/
@[expose] def genDouglasRachford (β : ℝ) (P_A P_B : E → E) (x : E) : E :=
  (1 - β / 2) • x + (β / 2) • reflectOp P_B (reflectOp P_A x)

/-- Definitional unfolding of `genDouglasRachford`. -/
theorem genDouglasRachford_def (β : ℝ) (P_A P_B : E → E) :
    genDouglasRachford β P_A P_B =
      fun x ↦ (1 - β / 2) • x + (β / 2) • reflectOp P_B (reflectOp P_A x) := rfl

/-- Pointwise evaluation of `genDouglasRachford`. -/
@[grind =]
theorem genDouglasRachford_apply (β : ℝ) (P_A P_B : E → E) (x : E) :
    genDouglasRachford β P_A P_B x =
      (1 - β / 2) • x + (β / 2) • reflectOp P_B (reflectOp P_A x) := rfl

/-- At relaxation parameter $\beta = 0$, `genDouglasRachford` reduces to the identity. -/
@[simp, grind =]
theorem genDouglasRachford_zero (P_A P_B : E → E) : genDouglasRachford 0 P_A P_B = id := by
  ext x; rw [genDouglasRachford_apply]; norm_num

/-- Double-reflection displacement identity:
$R_B(R_A(x)) - x = 2 (P_B(R_A(x)) - P_A(x))$. -/
theorem reflectOp_comp_reflectOp_sub_self (P_A P_B : E → E) (x : E) :
    reflectOp P_B (reflectOp P_A x) - x = (2 : ℝ) • (P_B (reflectOp P_A x) - P_A x) := by
  rw [reflectOp_apply, reflectOp_apply P_A x, smul_sub]; abel

/-- Projection-difference reformulation of the generalized Douglas–Rachford operator:
$\mathrm{GDR}_\beta(x) = x + \beta (P_B(R_A(x)) - P_A(x))$. -/
theorem genDouglasRachford_eq_add_smul (β : ℝ) (P_A P_B : E → E) (x : E) :
    genDouglasRachford β P_A P_B x = x + β • (P_B (reflectOp P_A x) - P_A x) := by
  have href : reflectOp P_B (reflectOp P_A x) =
      x + (2 : ℝ) • (P_B (reflectOp P_A x) - P_A x) := by
    rw [← reflectOp_comp_reflectOp_sub_self]; abel
  have h1 : (1 - β / 2) + β / 2 = (1 : ℝ) := by ring
  have h2 : (β / 2) * 2 = β := by ring
  rw [genDouglasRachford_apply, href, smul_add, smul_smul, ← add_assoc, ← add_smul, h1, one_smul,
    h2]

/-- Single parameterized double-reflection step
$(R_B[\delta] \circ R_A[\delta])(x) = R_B[\delta](R_A[\delta](x))$. -/
@[expose] def doubleReflectStep (δ : ℝ) (P_A P_B : E → E) (x : E) : E :=
  dampedReflectOp δ P_B (dampedReflectOp δ P_A x)

/-- Definitional unfolding of `doubleReflectStep`. -/
theorem doubleReflectStep_def (δ : ℝ) (P_A P_B : E → E) :
    doubleReflectStep δ P_A P_B = fun x ↦ dampedReflectOp δ P_B (dampedReflectOp δ P_A x) := rfl

/-- Pointwise evaluation of `doubleReflectStep`. -/
@[grind =]
theorem doubleReflectStep_apply (δ : ℝ) (P_A P_B : E → E) (x : E) :
    doubleReflectStep δ P_A P_B x = dampedReflectOp δ P_B (dampedReflectOp δ P_A x) := rfl

/-- At $\delta = 0$, `doubleReflectStep` reduces to the pure double reflection $R_B \circ R_A$. -/
@[simp, grind =]
theorem doubleReflectStep_zero (P_A P_B : E → E) :
    doubleReflectStep 0 P_A P_B = fun x ↦ reflectOp P_B (reflectOp P_A x) := by
  ext x; rw [doubleReflectStep_apply, dampedReflectOp_zero, dampedReflectOp_zero]

/-- At $\delta = 1$, `doubleReflectStep` reduces to alternating projections $P_B \circ P_A$. -/
@[simp, grind =]
theorem doubleReflectStep_one (P_A P_B : E → E) :
    doubleReflectStep 1 P_A P_B = fun x ↦ P_B (P_A x) := by
  ext x; rw [doubleReflectStep_apply, dampedReflectOp_one, dampedReflectOp_one]

/-- Tuneable multi-double-reflector operator
$\mathrm{DR}_n[\delta](x) = \frac{1}{1 + n} \sum_{r = 0}^n (R_B[\delta] \circ R_A[\delta])^r(x)$. -/
@[expose] def doubleReflectDR (n : ℕ) (δ : ℝ) (P_A P_B : E → E) (x : E) : E :=
  (1 + (n : ℝ))⁻¹ • ∑ r ∈ Finset.range (n + 1), (doubleReflectStep δ P_A P_B)^[r] x

/-- Definitional unfolding of `doubleReflectDR`. -/
theorem doubleReflectDR_def (n : ℕ) (δ : ℝ) (P_A P_B : E → E) :
    doubleReflectDR n δ P_A P_B =
      fun x ↦ (1 + (n : ℝ))⁻¹ • ∑ r ∈ Finset.range (n + 1), (doubleReflectStep δ P_A P_B)^[r] x :=
  rfl

/-- Pointwise evaluation of `doubleReflectDR`. -/
@[grind =]
theorem doubleReflectDR_apply (n : ℕ) (δ : ℝ) (P_A P_B : E → E) (x : E) :
    doubleReflectDR n δ P_A P_B x =
      (1 + (n : ℝ))⁻¹ • ∑ r ∈ Finset.range (n + 1), (doubleReflectStep δ P_A P_B)^[r] x := rfl

/-- At $n = 0$ double reflections, `doubleReflectDR` acts as the identity for every $\delta$. -/
@[simp, grind =]
theorem doubleReflectDR_zero (δ : ℝ) (P_A P_B : E → E) (x : E) :
    doubleReflectDR 0 δ P_A P_B x = x := by
  rw [doubleReflectDR_apply]; simp

/-- At $n = 1$ and $\delta = 0$, `doubleReflectDR` recovers the standard Douglas–Rachford operator
`genDouglasRachford 1 P_A P_B`. -/
theorem doubleReflectDR_one_zero (P_A P_B : E → E) :
    doubleReflectDR 1 0 P_A P_B = genDouglasRachford 1 P_A P_B := by
  ext x
  rw [doubleReflectDR_apply, genDouglasRachford_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, doubleReflectStep_zero,
    Nat.cast_one]
  rw [smul_add]; norm_num

/-- Any common fixed point $P_A(x) = x$, $P_B(x) = x$ is fixed by `doubleReflectStep δ P_A P_B`. -/
theorem doubleReflectStep_eq_self_of_eq (δ : ℝ) {P_A P_B : E → E} {x : E}
    (hA : P_A x = x) (hB : P_B x = x) : doubleReflectStep δ P_A P_B x = x := by
  rw [doubleReflectStep_apply, dampedReflectOp_eq_self_of_eq δ hA,
    dampedReflectOp_eq_self_of_eq δ hB]

/-- Any common fixed point $P_A(x) = x$, $P_B(x) = x$ is fixed by every iterate of
`doubleReflectStep δ P_A P_B`. -/
theorem iterate_doubleReflectStep_eq_self_of_eq (r : ℕ) (δ : ℝ) {P_A P_B : E → E} {x : E}
    (hA : P_A x = x) (hB : P_B x = x) : (doubleReflectStep δ P_A P_B)^[r] x = x :=
  Function.IsFixedPt.iterate (doubleReflectStep_eq_self_of_eq δ hA hB) r

/-- Any fixed point of `doubleReflectStep δ P_A P_B` is fixed by `doubleReflectDR n δ P_A P_B`
for every $n \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem doubleReflectDR_eq_self_of_isFixedPt_step (n : ℕ) (δ : ℝ) {P_A P_B : E → E} {x : E}
    (hfix : Function.IsFixedPt (doubleReflectStep δ P_A P_B) x) :
    doubleReflectDR n δ P_A P_B x = x := by
  have hpos : (1 + (n : ℝ)) ≠ 0 := by positivity
  have hsum : ∑ r ∈ Finset.range (n + 1), (doubleReflectStep δ P_A P_B)^[r] x =
      (1 + (n : ℝ)) • x := by
    calc ∑ r ∈ Finset.range (n + 1), (doubleReflectStep δ P_A P_B)^[r] x
        = ∑ _r ∈ Finset.range (n + 1), x :=
          Finset.sum_congr rfl fun r _ ↦ hfix.iterate r
      _ = (n + 1 : ℕ) • x := by rw [Finset.sum_const, Finset.card_range]
      _ = (1 + (n : ℝ)) • x := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, add_comm]
  rw [doubleReflectDR_apply, hsum, smul_smul, inv_mul_cancel₀ hpos, one_smul]

/-- Any common fixed point $P_A(x) = x$, $P_B(x) = x$ is fixed by `doubleReflectDR n δ P_A P_B`
for every $n \in \mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem doubleReflectDR_eq_self_of_eq (n : ℕ) (δ : ℝ) {P_A P_B : E → E} {x : E}
    (hA : P_A x = x) (hB : P_B x = x) : doubleReflectDR n δ P_A P_B x = x :=
  doubleReflectDR_eq_self_of_isFixedPt_step n δ (doubleReflectStep_eq_self_of_eq δ hA hB)

/-- Any common fixed point $P_A(x) = x$, $P_B(x) = x$ is fixed by `genDouglasRachford β P_A P_B`
for every $\beta \in \mathbb{R}$. -/
theorem genDouglasRachford_eq_self_of_eq (β : ℝ) {P_A P_B : E → E} {x : E}
    (hA : P_A x = x) (hB : P_B x = x) : genDouglasRachford β P_A P_B x = x := by
  rw [genDouglasRachford_eq_add_smul, reflectOp_eq_self_of_eq hA, hB, hA, sub_self, smul_zero,
    add_zero]

/-- Fixed points of the pure double reflection $R_B \circ R_A$ are characterized by the projection
agreement $P_B(R_A(x)) = P_A(x)$. -/
theorem reflectOp_comp_reflectOp_eq_self_iff {P_A P_B : E → E} {x : E} :
    reflectOp P_B (reflectOp P_A x) = x ↔ P_B (reflectOp P_A x) = P_A x := by
  rw [← sub_eq_zero, reflectOp_comp_reflectOp_sub_self, smul_eq_zero]
  simp [sub_eq_zero]

/-- At $\delta = 0$, whenever $P_B(R_A(x)) = P_A(x)$ (in particular when $x$ lies in a local
feasible basin), the pure double reflector $R_B \circ R_A$ fixes $x$ and hence
`doubleReflectDR n 0 P_A P_B x = x` for every $n \in \mathbb{N}$. -/
theorem doubleReflectDR_zero_eq_self_of_proj_eq (n : ℕ) {P_A P_B : E → E} {x : E}
    (hproj : P_B (reflectOp P_A x) = P_A x) :
    doubleReflectDR n 0 P_A P_B x = x := by
  refine doubleReflectDR_eq_self_of_isFixedPt_step n 0 ?_
  rw [Function.IsFixedPt, doubleReflectStep_zero]
  exact reflectOp_comp_reflectOp_eq_self_iff.mpr hproj

/-- For $\beta \ne 0$, fixed points of `genDouglasRachford β P_A P_B` coincide with fixed points of
the double reflection $R_B \circ R_A$. -/
theorem genDouglasRachford_eq_self_iff_reflectOp {β : ℝ} (hβ : β ≠ 0) {P_A P_B : E → E} {x : E} :
    genDouglasRachford β P_A P_B x = x ↔ reflectOp P_B (reflectOp P_A x) = x := by
  rw [genDouglasRachford_eq_add_smul, add_eq_left, smul_eq_zero, or_iff_right hβ, sub_eq_zero,
    reflectOp_comp_reflectOp_eq_self_iff]

/-- For $\beta \ne 0$, `genDouglasRachford β P_A P_B x = x` holds if and only if
$P_B(R_A(x)) = P_A(x)$. -/
theorem genDouglasRachford_eq_self_iff_proj_eq {β : ℝ} (hβ : β ≠ 0) {P_A P_B : E → E} {x : E} :
    genDouglasRachford β P_A P_B x = x ↔ P_B (reflectOp P_A x) = P_A x := by
  rw [genDouglasRachford_eq_self_iff_reflectOp hβ, reflectOp_comp_reflectOp_eq_self_iff]

/-- Fixed-point-implies-solution principle at the module level: if $\beta \ne 0$, $P_A(x) \in A$,
and $P_B(R_A(x)) \in B$, then every fixed point $x$ of `genDouglasRachford β P_A P_B` produces a
feasible point $P_A(x) \in A \cap B$. -/
theorem mem_inter_of_isFixedPt_genDouglasRachford {β : ℝ} (hβ : β ≠ 0) {A B : Set E}
    {P_A P_B : E → E} {x : E} (hA : P_A x ∈ A) (hB : P_B (reflectOp P_A x) ∈ B)
    (hfix : IsFixedPt (genDouglasRachford β P_A P_B) x) : P_A x ∈ A ∩ B :=
  ⟨hA, ((genDouglasRachford_eq_self_iff_proj_eq hβ).mp hfix.eq) ▸ hB⟩

/-- Iterates of `genDouglasRachford β P_A P_B` coincide with the constant-weight
Krasnoselskii–Mann sequence of $R_B \circ R_A$ with weight $\beta / 2$. -/
theorem iterate_genDouglasRachford_eq_krasnoselskiiMann (β : ℝ) (P_A P_B : E → E) (x₀ : E)
    (k : ℕ) :
    (genDouglasRachford β P_A P_B)^[k] x₀ =
      krasnoselskiiMann (reflectOp P_B ∘ reflectOp P_A) (fun _ ↦ β / 2) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', krasnoselskiiMann_succ, ih, genDouglasRachford_apply,
      Function.comp_apply]

end ModuleOperators

section NormedOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Norm scaling of the damped reflection displacement from the projection point:
$\|R_P[\delta](x) - P(x)\| = |1 - \delta| \|x - P(x)\|$. -/
theorem norm_dampedReflectOp_sub_proj (δ : ℝ) (P : E → E) (x : E) :
    ‖dampedReflectOp δ P x - P x‖ = |1 - δ| * ‖x - P x‖ := by
  rw [dampedReflectOp_sub_proj, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs]

/-- Douglas–Rachford constraint error $\epsilon(x) = \|P_A(x) - P_B(R_A(x))\|$ measuring the
discrepancy between the $A$-projection and the reflected $B$-projection. -/
@[expose] def constraintError (P_A P_B : E → E) (x : E) : ℝ := ‖P_A x - P_B (reflectOp P_A x)‖

/-- Definitional unfolding of `constraintError`. -/
theorem constraintError_def (P_A P_B : E → E) :
    constraintError P_A P_B = fun x ↦ ‖P_A x - P_B (reflectOp P_A x)‖ := rfl

/-- Pointwise evaluation of `constraintError`. -/
@[grind =]
theorem constraintError_apply (P_A P_B : E → E) (x : E) :
    constraintError P_A P_B x = ‖P_A x - P_B (reflectOp P_A x)‖ := rfl

/-- Nonnegativity of `constraintError`. -/
theorem constraintError_nonneg (P_A P_B : E → E) (x : E) : 0 ≤ constraintError P_A P_B x :=
  norm_nonneg _

/-- The constraint error vanishes at $x$ if and only if $P_B(R_A(x)) = P_A(x)$. -/
@[simp, grind =]
theorem constraintError_eq_zero_iff {P_A P_B : E → E} {x : E} :
    constraintError P_A P_B x = 0 ↔ P_B (reflectOp P_A x) = P_A x := by
  rw [constraintError_apply, norm_sub_eq_zero_iff, eq_comm]

/-- Step length of `genDouglasRachford β P_A P_B` in terms of `constraintError`:
$\|\mathrm{GDR}_\beta(x) - x\| = |\beta| \, \epsilon(x)$. -/
theorem norm_genDouglasRachford_sub_self (β : ℝ) (P_A P_B : E → E) (x : E) :
    ‖genDouglasRachford β P_A P_B x - x‖ = |β| * constraintError P_A P_B x := by
  rw [genDouglasRachford_eq_add_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    constraintError_apply, norm_sub_rev]

/-- Norm of the double-reflection residual $x - R_B(R_A(x))$ equals twice `constraintError`. -/
theorem norm_sub_reflectOp_comp_reflectOp (P_A P_B : E → E) (x : E) :
    ‖x - reflectOp P_B (reflectOp P_A x)‖ = 2 * constraintError P_A P_B x := by
  rw [norm_sub_rev, reflectOp_comp_reflectOp_sub_self, norm_smul, Real.norm_ofNat,
    constraintError_apply, norm_sub_rev]

/-- At any common fixed point $P_A(x) = x$, $P_B(x) = x$, the constraint error vanishes. -/
theorem constraintError_eq_zero_of_eq {P_A P_B : E → E} {x : E}
    (hA : P_A x = x) (hB : P_B x = x) : constraintError P_A P_B x = 0 := by
  rw [constraintError_eq_zero_iff, reflectOp_eq_self_of_eq hA, hB, hA]

/-- For $\beta \ne 0$, `genDouglasRachford β P_A P_B x = x` holds if and only if
`constraintError P_A P_B x = 0`. -/
theorem genDouglasRachford_eq_self_iff_constraintError_eq_zero {β : ℝ} (hβ : β ≠ 0)
    {P_A P_B : E → E} {x : E} :
    genDouglasRachford β P_A P_B x = x ↔ constraintError P_A P_B x = 0 := by
  rw [genDouglasRachford_eq_self_iff_proj_eq hβ, constraintError_eq_zero_iff]

/-- Zero constraint error implies feasibility of the $A$-projection: if $P_A(x) \in A$,
$P_B(R_A(x)) \in B$, and `constraintError P_A P_B x = 0`, then $P_A(x) \in A \cap B$. -/
theorem mem_inter_of_constraintError_eq_zero {A B : Set E} {P_A P_B : E → E} {x : E}
    (hA : P_A x ∈ A) (hB : P_B (reflectOp P_A x) ∈ B) (herr : constraintError P_A P_B x = 0) :
    P_A x ∈ A ∩ B :=
  ⟨hA, (constraintError_eq_zero_iff.mp herr) ▸ hB⟩

/-- If $P_A$ and $P_B$ are metric projection selectors onto $A$ and $B$, every feasible point
$x \in A \cap B$ is fixed by `doubleReflectDR n δ P_A P_B`. -/
theorem doubleReflectDR_eq_self_of_mem_inter (n : ℕ) (δ : ℝ) {A B : Set E} {P_A P_B : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) {x : E} (hx : x ∈ A ∩ B) :
    doubleReflectDR n δ P_A P_B x = x :=
  doubleReflectDR_eq_self_of_eq n δ (hPA.apply_eq_self_of_mem hx.1)
    (hPB.apply_eq_self_of_mem hx.2)

/-- If $P_A$ and $P_B$ are metric projection selectors onto $A$ and $B$, every feasible point
$x \in A \cap B$ is fixed by `genDouglasRachford β P_A P_B`. -/
theorem genDouglasRachford_eq_self_of_mem_inter (β : ℝ) {A B : Set E} {P_A P_B : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) {x : E} (hx : x ∈ A ∩ B) :
    genDouglasRachford β P_A P_B x = x :=
  genDouglasRachford_eq_self_of_eq β (hPA.apply_eq_self_of_mem hx.1)
    (hPB.apply_eq_self_of_mem hx.2)

/-- If $P_A$ and $P_B$ are metric projection selectors onto $A$ and $B$, every feasible point
$x \in A \cap B$ has `constraintError P_A P_B x = 0`. -/
theorem constraintError_eq_zero_of_mem_inter {A B : Set E} {P_A P_B : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) {x : E} (hx : x ∈ A ∩ B) :
    constraintError P_A P_B x = 0 :=
  constraintError_eq_zero_of_eq (hPA.apply_eq_self_of_mem hx.1) (hPB.apply_eq_self_of_mem hx.2)

/-- If $P_A$ and $P_B$ are metric projection selectors onto $A$ and $B$, any point $x$ with
`constraintError P_A P_B x = 0` yields a feasible solution $P_A(x) \in A \cap B$. -/
theorem mem_inter_of_constraintError_eq_zero_of_isMetricProj {A B : Set E} {P_A P_B : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) {x : E}
    (herr : constraintError P_A P_B x = 0) : P_A x ∈ A ∩ B :=
  mem_inter_of_constraintError_eq_zero (hPA.apply_mem x)
    (hPB.apply_mem (reflectOp P_A x)) herr

/-- If $P_A$ and $P_B$ are metric projection selectors onto $A$ and $B$ and $\beta \ne 0$, every
fixed point $x$ of `genDouglasRachford β P_A P_B` yields a feasible solution
$P_A(x) \in A \cap B$. -/
theorem mem_inter_of_isFixedPt_genDouglasRachford_of_isMetricProj {β : ℝ} (hβ : β ≠ 0)
    {A B : Set E} {P_A P_B : E → E}
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) {x : E}
    (hfix : IsFixedPt (genDouglasRachford β P_A P_B) x) : P_A x ∈ A ∩ B :=
  mem_inter_of_isFixedPt_genDouglasRachford hβ (hPA.apply_mem x)
    (hPB.apply_mem (reflectOp P_A x)) hfix

end NormedOperators

section HilbertAndZamfirescu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space, the pure reflector `reflectOp P_A` of a metric projection
selector onto a convex set $A$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_reflectOp_of_convex {A : Set E} {P_A : E → E}
    (hA : Convex ℝ A) (hPA : VariationalAnalysis.IsMetricProj A P_A) :
    LipschitzWith 1 (reflectOp P_A) :=
  isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp
    (hPA.isFirmlyNonexpansive_of_convex hA)

/-- In a real inner product space, the composite reflector $R_B \circ R_A$ of metric projection
selectors onto convex sets $A$ and $B$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_reflectOp_comp_of_convex {A B : Set E} {P_A P_B : E → E}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) :
    LipschitzWith 1 (reflectOp P_B ∘ reflectOp P_A) := by
  simpa using (lipschitzWith_one_reflectOp_of_convex hB hPB).comp
    (lipschitzWith_one_reflectOp_of_convex hA hPA)

/-- In a real inner product space, for $\beta \in (0, 2)$ and metric projection selectors $P_A, P_B$
onto convex sets $A, B$, `genDouglasRachford β P_A P_B` is $(\beta / 2)$-averaged. -/
theorem isAveraged_genDouglasRachford_of_convex {β : ℝ} (hβ : β ∈ Set.Ioo 0 2) {A B : Set E}
    {P_A P_B : E → E} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) :
    IsAveraged (β / 2) (genDouglasRachford β P_A P_B) :=
  isAveraged_iff.mpr ⟨⟨by linarith [hβ.1], by linarith [hβ.2]⟩, reflectOp P_B ∘ reflectOp P_A,
    lipschitzWith_one_reflectOp_comp_of_convex hA hB hPA hPB, fun _ ↦ rfl⟩

/-- In a real inner product space, for $\beta \in (0, 2)$ and metric projection selectors $P_A, P_B$
onto convex sets $A, B$, the Generalized Douglas–Rachford orbit from any initial point $x_0$ is
Fejér monotone with respect to `Function.fixedPoints (genDouglasRachford β P_A P_B)`. -/
theorem isFejerMonotone_fixedPoints_iterate_genDouglasRachford_of_convex {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 2) {A B : Set E} {P_A P_B : E → E}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) (x₀ : E) :
    Metric.IsFejerMonotone (Function.fixedPoints (genDouglasRachford β P_A P_B))
      (fun k ↦ (genDouglasRachford β P_A P_B)^[k] x₀) := by
  have hlip : LipschitzWith 1 (genDouglasRachford β P_A P_B) :=
    (isAveraged_genDouglasRachford_of_convex hβ hA hB hPA hPB).lipschitzWith_one
  refine Metric.isFejerMonotone_iff.mpr fun z hz k ↦ ?_
  calc dist ((genDouglasRachford β P_A P_B)^[k + 1] x₀) z
      = dist (genDouglasRachford β P_A P_B ((genDouglasRachford β P_A P_B)^[k] x₀))
          (genDouglasRachford β P_A P_B z) := by
        rw [Function.iterate_succ_apply', hz.eq]
    _ ≤ 1 * dist ((genDouglasRachford β P_A P_B)^[k] x₀) z := hlip.dist_le_mul _ z
    _ = dist ((genDouglasRachford β P_A P_B)^[k] x₀) z := by simp

/-- Asymptotic vanishing of `constraintError` along Generalized Douglas–Rachford iterates in the
convex real inner product space setting whenever a fixed point exists and $\beta \in (0, 2)$. -/
theorem tendsto_constraintError_iterate_genDouglasRachford_zero {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 2) {A B : Set E} {P_A P_B : E → E}
    (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hPA : VariationalAnalysis.IsMetricProj A P_A)
    (hPB : VariationalAnalysis.IsMetricProj B P_B) (x₀ : E)
    (hfix : (Function.fixedPoints (genDouglasRachford β P_A P_B)).Nonempty) :
    Tendsto (fun k ↦ constraintError P_A P_B ((genDouglasRachford β P_A P_B)^[k] x₀))
      atTop (𝓝 0) := by
  let N : E → E := reflectOp P_B ∘ reflectOp P_A
  have hN : LipschitzWith 1 N := lipschitzWith_one_reflectOp_comp_of_convex hA hB hPA hPB
  have hμ0 : ∀ _n : ℕ, 0 ≤ β / 2 := fun _ ↦ by linarith [hβ.1]
  have hμ1 : ∀ _n : ℕ, β / 2 ≤ 1 := fun _ ↦ by linarith [hβ.2]
  have hc_ne : (β / 2) * (1 - β / 2) ≠ 0 :=
    mul_ne_zero (by linarith [hβ.1]) (by linarith [hβ.2])
  have hdiv : ¬ Summable (fun _n : ℕ ↦ (β / 2) * (1 - β / 2)) :=
    mt Summable.tendsto_atTop_zero (by simpa using hc_ne)
  have hfixN : (Function.fixedPoints N).Nonempty := by
    obtain ⟨z, hz⟩ := hfix
    exact ⟨z, (genDouglasRachford_eq_self_iff_reflectOp hβ.1.ne').mp hz⟩
  have hmul := (tendsto_norm_sub_krasnoselskiiMann_zero hN hμ0 hμ1 hdiv x₀ hfixN).const_mul
    (1 / 2 : ℝ)
  rw [mul_zero] at hmul
  refine hmul.congr fun k ↦ ?_
  rw [← iterate_genDouglasRachford_eq_krasnoselskiiMann]
  dsimp only [N, Function.comp_apply]
  rw [norm_sub_reflectOp_comp_reflectOp]
  ring

/-- Almost-everywhere simultaneous nearest-point uniqueness for two nonempty closed (possibly
nonconvex) constraint sets $A, B$ in a finite-dimensional real inner product space equipped with an
additive Haar measure $\mu$ (Zamfirescu's theorem applied to $(A, B)$). -/
theorem ae_existsUnique_nearestPts_pair [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {A B : Set E} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hBne : B.Nonempty) (hBcl : IsClosed B) (μ : MeasureTheory.Measure E)
    [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, (∃! a, a ∈ VariationalAnalysis.nearestPts A x) ∧
      (∃! b, b ∈ VariationalAnalysis.nearestPts B x) :=
  (VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed hAne hAcl μ).and
    (VariationalAnalysis.ae_existsUnique_mem_nearestPts_of_isClosed hBne hBcl μ)

end HilbertAndZamfirescu

end Papers.arxiv_2106_05206
