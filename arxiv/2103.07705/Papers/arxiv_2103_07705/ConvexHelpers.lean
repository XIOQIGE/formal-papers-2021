module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Convex.StrictMajorization

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schur Convexity, Multiplicative Karamata, and Tail-Splitting Helpers

Analytic, Schur-convexity, and majorization helpers (under standard Lean axioms) for
`arXiv:2103.07705v1`:

1. **Strict convexity, concavity, and Schur convexity**:
   - `t ↦ t ^ α` on `[1, ∞)` for `α ∈ (-∞, 0) ∪ (1, ∞)` (strictly convex) and `α ∈ (0, 1)`
     (strictly concave), used for the variable first Zagreb index `M_1^α`.
   - `t ↦ t * a ^ t` on `[1, ∞)` (for `a > 1` or `0 < a ≤ exp(-2)`) and on `[2, ∞)` (for `a > 1`
     or `0 < a ≤ exp(-1)`), used for the variable sum exdeg index `SEI_a`.
   - `t ↦ t * log t` (equivalently `log (t ^ t)`) and `t ↦ log t` on `[1, ∞)`, used for the
     modified Narumi–Katayama index `NK^*` and the Narumi–Katayama index `NK`, together with
     restrictions to `[2, ∞)`.
   - `IsStrictSchurConvexOn`, `IsStrictSchurConcaveOn`, Schur-convexity and strict Schur-convexity
     of separable sums `x ↦ ∑ i, f (x i)` (`TauCeti.IsSchurConvexOn`, `TauCeti.IsSchurConcaveOn`),
     and strict Schur-convexity/concavity of `x ↦ ∑ i, (x i) ^ α` on `[1, ∞)^n`.
2. **Multiplicative Karamata wrappers**: inequalities, strict inequalities, and equality
   characterizations for products `∏ i, f (x i)` when `log ∘ f` is convex, concave, strictly
   convex, or strictly concave.
3. **Tail-splitting helpers**: restriction of `TauCeti.MajorizedBy x y` to `Fin m` (`m ≤ n`) when
   `x` and `y` agree on indices `i ≥ m`, yielding Karamata bounds and equality characterizations
   for convex or log-convex functions defined only on the head domain (such as `[2, ∞)` for graphs
   with a fixed number of pendant vertices).

## Main declarations

* `Papers.arxiv_2103_07705.strictConvexOn_rpow_Ici_one`,
  `Papers.arxiv_2103_07705.strictConcaveOn_rpow_Ici_one`,
  `Papers.arxiv_2103_07705.strictConvexOn_mul_rpow_Ici_one`,
  `Papers.arxiv_2103_07705.strictConvexOn_mul_rpow_Ici_two`,
  `Papers.arxiv_2103_07705.strictConvexOn_mul_log_Ici_one`,
  `Papers.arxiv_2103_07705.strictConcaveOn_log_Ici_one`,
  `Papers.arxiv_2103_07705.strictConvexOn_log_rpow_self_Ici_one`,
  `Papers.arxiv_2103_07705.convexOn_log_rpow_self_Ici_one`,
  `Papers.arxiv_2103_07705.strictConcaveOn_log_comp_id_Ici_one`,
  `Papers.arxiv_2103_07705.IsStrictSchurConvexOn`,
  `Papers.arxiv_2103_07705.IsStrictSchurConcaveOn`,
  `Papers.arxiv_2103_07705.isSchurConvexOn_sum_of_convexOn`,
  `Papers.arxiv_2103_07705.isSchurConcaveOn_sum_of_concaveOn`,
  `Papers.arxiv_2103_07705.isStrictSchurConvexOn_sum_of_strictConvexOn`,
  `Papers.arxiv_2103_07705.isStrictSchurConcaveOn_sum_of_strictConcaveOn`,
  `Papers.arxiv_2103_07705.isStrictSchurConvexOn_rpow_sum`,
  `Papers.arxiv_2103_07705.isStrictSchurConcaveOn_rpow_sum`
* `Papers.arxiv_2103_07705.prod_comp_le_of_log_convexOn`,
  `Papers.arxiv_2103_07705.prod_comp_ge_of_log_concaveOn`,
  `Papers.arxiv_2103_07705.prod_comp_lt_of_log_strictConvexOn`,
  `Papers.arxiv_2103_07705.prod_comp_gt_of_log_strictConcaveOn`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_exists_perm_of_log_strictConvexOn`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_exists_perm_of_log_strictConcaveOn`
* `Papers.arxiv_2103_07705.majorizedBy_castLE`,
  `Papers.arxiv_2103_07705.decSort_castLE_eq_iff_decSort_eq`,
  `Papers.arxiv_2103_07705.sum_comp_le_of_convexOn_tail_eq`,
  `Papers.arxiv_2103_07705.sum_comp_ge_of_concaveOn_tail_eq`,
  `Papers.arxiv_2103_07705.sum_comp_eq_iff_decSort_eq_of_strictConvexOn_tail_eq`,
  `Papers.arxiv_2103_07705.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn_tail_eq`,
  `Papers.arxiv_2103_07705.prod_comp_le_of_log_convexOn_tail_eq`,
  `Papers.arxiv_2103_07705.prod_comp_ge_of_log_concaveOn_tail_eq`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn_tail_eq`,
  `Papers.arxiv_2103_07705.prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn_tail_eq`

## Source correspondence

Corresponds to Section 2 (`Schur convexity`, lines 275–299) and supports the analytic,
multiplicative-index, and fixed-pendant-count majorization arguments in Sections 3–5 of
Martínez-Pérez and Rodríguez (`arXiv:2103.07705`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07705

/-! ### 1. Strict convexity and concavity of test functions -/

section TestFunctions

private lemma deriv2_mul_rpow {a : ℝ} (ha : 0 < a) (t : ℝ) :
    deriv^[2] (fun u : ℝ ↦ u * a ^ u) t = a ^ t * Real.log a * (2 + t * Real.log a) := by
  have h1 : deriv (fun u : ℝ ↦ u * a ^ u) = fun u : ℝ ↦ a ^ u * (1 + u * Real.log a) := by
    ext u
    have hd : HasDerivAt (fun u : ℝ ↦ u * a ^ u)
        (1 * a ^ u + u * (a ^ u * Real.log a)) u :=
      (hasDerivAt_id' u).mul (Real.hasStrictDerivAt_const_rpow ha u).hasDerivAt
    rw [hd.deriv]
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ a ^ u * (1 + u * Real.log a))
      ((a ^ t * Real.log a) * (1 + t * Real.log a) + a ^ t * (1 * Real.log a)) t :=
    (Real.hasStrictDerivAt_const_rpow ha t).hasDerivAt.mul
      (((hasDerivAt_id' t).mul_const (Real.log a)).const_add 1)
  rw [Function.iterate_succ_apply', Function.iterate_one, h1, h2.deriv]
  ring

private lemma strictConvexOn_mul_rpow_Ici {a c : ℝ} (ha : 0 < a)
    (hpos : ∀ t : ℝ, c < t → 0 < Real.log a * (2 + t * Real.log a)) :
    StrictConvexOn ℝ (Set.Ici c) (fun t : ℝ ↦ t * a ^ t) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici c)
    (continuous_id.mul (Real.continuous_const_rpow ha.ne')).continuousOn fun t ht ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [deriv2_mul_rpow ha t, mul_assoc]
  exact mul_pos (Real.rpow_pos_of_pos ha t) (hpos t ht)

/-- For $\alpha \in (-\infty, 0) \cup (1, \infty)$, the power function $t \mapsto t^\alpha$ is
strictly convex on $[1, \infty)$. -/
theorem strictConvexOn_rpow_Ici_one {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (fun t : ℝ ↦ t ^ α) := by
  rcases hα with hα | hα
  · refine strictConvexOn_of_deriv2_pos' (convex_Ici (1 : ℝ)) ?_ ?_
    · exact fun t ht ↦
        (Real.continuousAt_rpow_const t α
          (Or.inl (zero_lt_one.trans_le ht).ne')).continuousWithinAt
    · intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hderiv_eq :
          deriv (fun u : ℝ ↦ u ^ α) =ᶠ[nhds t] fun u : ℝ ↦ α * u ^ (α - 1) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with u hu
        exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
      have hd2 : HasDerivAt (fun u : ℝ ↦ α * u ^ (α - 1))
          (α * ((α - 1) * t ^ (α - 1 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul α
      have hiter : deriv^[2] (fun u : ℝ ↦ u ^ α) t = α * ((α - 1) * t ^ (α - 1 - 1)) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq.deriv_eq, hd2.deriv]
      rw [hiter]
      exact mul_pos_of_neg_of_neg hα
        (mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos ht_pos _))
  · exact (strictConvexOn_rpow hα).subset (fun _ hx ↦ zero_le_one.trans hx) (convex_Ici 1)

/-- For $\alpha \in (0, 1)$, the power function $t \mapsto t^\alpha$ is strictly concave on
$[1, \infty)$. -/
theorem strictConcaveOn_rpow_Ici_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (fun t : ℝ ↦ t ^ α) :=
  (Real.strictConcaveOn_rpow hα0 hα1).subset (fun _ hx ↦ zero_le_one.trans hx) (convex_Ici 1)

/-- For $a > 1$ or $0 < a \le e^{-2}$, the function $t \mapsto t a^t$ is strictly convex on
$[1, \infty)$. -/
theorem strictConvexOn_mul_rpow_Ici_one {a : ℝ}
    (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-2))) :
    StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (fun t : ℝ ↦ t * a ^ t) := by
  rcases ha with ha | ⟨ha0, ha2⟩
  · refine strictConvexOn_mul_rpow_Ici (zero_lt_one.trans ha) fun t ht ↦ ?_
    have hlog : 0 < Real.log a := Real.log_pos ha
    exact mul_pos hlog (by nlinarith)
  · refine strictConvexOn_mul_rpow_Ici ha0 fun t ht ↦ ?_
    have hlog : Real.log a ≤ -2 := by
      simpa only [Real.log_exp] using Real.log_le_log ha0 ha2
    have hmul : t * Real.log a ≤ t * (-2) := mul_le_mul_of_nonneg_left hlog (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- For $a > 1$ or $0 < a \le e^{-1}$, the function $t \mapsto t a^t$ is strictly convex on
$[2, \infty)$. -/
theorem strictConvexOn_mul_rpow_Ici_two {a : ℝ}
    (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-1))) :
    StrictConvexOn ℝ (Set.Ici (2 : ℝ)) (fun t : ℝ ↦ t * a ^ t) := by
  rcases ha with ha | ⟨ha0, ha1⟩
  · refine strictConvexOn_mul_rpow_Ici (zero_lt_one.trans ha) fun t ht ↦ ?_
    have hlog : 0 < Real.log a := Real.log_pos ha
    exact mul_pos hlog (by nlinarith)
  · refine strictConvexOn_mul_rpow_Ici ha0 fun t ht ↦ ?_
    have hlog : Real.log a ≤ -1 := by
      simpa only [Real.log_exp] using Real.log_le_log ha0 ha1
    have hmul : t * Real.log a ≤ t * (-1) := mul_le_mul_of_nonneg_left hlog (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- The function $t \mapsto t \log t$ is strictly convex on $[1, \infty)$. -/
theorem strictConvexOn_mul_log_Ici_one :
    StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
  Real.strictConvexOn_mul_log.subset (fun _ hx ↦ zero_le_one.trans hx) (convex_Ici 1)

/-- The natural logarithm $t \mapsto \log t$ is strictly concave on $[1, \infty)$. -/
theorem strictConcaveOn_log_Ici_one : StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) Real.log :=
  strictConcaveOn_log_Ioi.subset (fun _ hx ↦ zero_lt_one.trans_le hx) (convex_Ici 1)

/-- The composite $t \mapsto (\log \circ \mathrm{id})(t)$ is strictly concave on $[1, \infty)$. -/
theorem strictConcaveOn_log_comp_id_Ici_one :
    StrictConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ id) :=
  strictConcaveOn_log_Ici_one

/-- The composite $t \mapsto (\log \circ \mathrm{id})(t)$ is concave on $[1, \infty)$. -/
theorem concaveOn_log_comp_id_Ici_one :
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ id) :=
  strictConcaveOn_log_comp_id_Ici_one.concaveOn

/-- The function $t \mapsto \log(t^t)$ is strictly convex on $[1, \infty)$. -/
theorem strictConvexOn_log_rpow_self_Ici_one :
    StrictConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun t : ℝ ↦ t ^ t) :=
  strictConvexOn_mul_log_Ici_one.congr fun t ht ↦
    (Real.log_rpow (zero_lt_one.trans_le ht) t).symm

/-- The function $t \mapsto \log(t^t)$ is convex on $[1, \infty)$. -/
theorem convexOn_log_rpow_self_Ici_one :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun t : ℝ ↦ t ^ t) :=
  strictConvexOn_log_rpow_self_Ici_one.convexOn

/-- Inclusion $[2, \infty) \subseteq [1, \infty)$. -/
theorem ici_two_subset_ici_one : Set.Ici (2 : ℝ) ⊆ Set.Ici (1 : ℝ) :=
  fun _ hx ↦ le_trans (by norm_num) hx

/-- For $\alpha \in (-\infty, 0) \cup (1, \infty)$, $t \mapsto t^\alpha$ is strictly convex on
$[2, \infty)$. -/
theorem strictConvexOn_rpow_Ici_two {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    StrictConvexOn ℝ (Set.Ici (2 : ℝ)) (fun t : ℝ ↦ t ^ α) :=
  (strictConvexOn_rpow_Ici_one hα).subset ici_two_subset_ici_one (convex_Ici 2)

/-- For $\alpha \in (0, 1)$, $t \mapsto t^\alpha$ is strictly concave on $[2, \infty)$. -/
theorem strictConcaveOn_rpow_Ici_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictConcaveOn ℝ (Set.Ici (2 : ℝ)) (fun t : ℝ ↦ t ^ α) :=
  (strictConcaveOn_rpow_Ici_one hα0 hα1).subset ici_two_subset_ici_one (convex_Ici 2)

/-- The function $t \mapsto t \log t$ is strictly convex on $[2, \infty)$. -/
theorem strictConvexOn_mul_log_Ici_two :
    StrictConvexOn ℝ (Set.Ici (2 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
  strictConvexOn_mul_log_Ici_one.subset ici_two_subset_ici_one (convex_Ici 2)

/-- The function $t \mapsto \log(t^t)$ is strictly convex on $[2, \infty)$. -/
theorem strictConvexOn_log_rpow_self_Ici_two :
    StrictConvexOn ℝ (Set.Ici (2 : ℝ)) (Real.log ∘ fun t : ℝ ↦ t ^ t) :=
  strictConvexOn_log_rpow_self_Ici_one.subset ici_two_subset_ici_one (convex_Ici 2)

/-- The natural logarithm $t \mapsto \log t$ is strictly concave on $[2, \infty)$. -/
theorem strictConcaveOn_log_Ici_two : StrictConcaveOn ℝ (Set.Ici (2 : ℝ)) Real.log :=
  strictConcaveOn_log_Ici_one.subset ici_two_subset_ici_one (convex_Ici 2)

/-- Strict Schur-convexity on a set `s ⊆ (Fin n → ℝ)`: whenever `y, x ∈ s` satisfy `y ≺ x` and
have distinct nonincreasing rearrangements (`decSort y ≠ decSort x`), `φ y < φ x`. -/
def IsStrictSchurConvexOn {n : ℕ} (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
    TauCeti.decSort y ≠ TauCeti.decSort x → φ y < φ x

/-- Definitional unfolding of `IsStrictSchurConvexOn`. -/
theorem isStrictSchurConvexOn_def {n : ℕ} (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsStrictSchurConvexOn s φ ↔
      ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
        TauCeti.decSort y ≠ TauCeti.decSort x → φ y < φ x := Iff.rfl

/-- Equivalence characterization of `IsStrictSchurConvexOn`. -/
@[simp, grind =]
theorem isStrictSchurConvexOn_iff {n : ℕ} {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConvexOn s φ ↔
      ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
        TauCeti.decSort y ≠ TauCeti.decSort x → φ y < φ x := Iff.rfl

/-- Strict Schur-concavity on a set `s ⊆ (Fin n → ℝ)`: whenever `y, x ∈ s` satisfy `y ≺ x` and
have distinct nonincreasing rearrangements (`decSort y ≠ decSort x`), `φ x < φ y`. -/
def IsStrictSchurConcaveOn {n : ℕ} (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
    TauCeti.decSort y ≠ TauCeti.decSort x → φ x < φ y

/-- Definitional unfolding of `IsStrictSchurConcaveOn`. -/
theorem isStrictSchurConcaveOn_def {n : ℕ} (s : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) → ℝ) :
    IsStrictSchurConcaveOn s φ ↔
      ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
        TauCeti.decSort y ≠ TauCeti.decSort x → φ x < φ y := Iff.rfl

/-- Equivalence characterization of `IsStrictSchurConcaveOn`. -/
@[simp, grind =]
theorem isStrictSchurConcaveOn_iff {n : ℕ} {s : Set (Fin n → ℝ)} {φ : (Fin n → ℝ) → ℝ} :
    IsStrictSchurConcaveOn s φ ↔
      ∀ ⦃y⦄, y ∈ s → ∀ ⦃x⦄, x ∈ s → TauCeti.MajorizedBy y x →
        TauCeti.decSort y ≠ TauCeti.decSort x → φ x < φ y := Iff.rfl

/-- If `f` is convex on a convex set `I ⊆ ℝ`, then `x ↦ ∑ i, f (x i)` is Schur-convex on `I^n`. -/
theorem isSchurConvexOn_sum_of_convexOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ I f) :
    TauCeti.IsSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) :=
  hf.isSchurConvexOn_sum

/-- If `f` is concave on a convex set `I ⊆ ℝ`, then `x ↦ ∑ i, f (x i)` is Schur-concave on `I^n`. -/
theorem isSchurConcaveOn_sum_of_concaveOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ I f) :
    TauCeti.IsSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) :=
  hf.isSchurConcaveOn_sum

/-- If `f` is strictly convex on a convex set `I ⊆ ℝ`, then `x ↦ ∑ i, f (x i)` is strictly
Schur-convex on `I^n`. -/
theorem isStrictSchurConvexOn_sum_of_strictConvexOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) :
    IsStrictSchurConvexOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) :=
  fun _ _ _ hx hyx hne ↦ hyx.sum_comp_lt_of_strictConvexOn hf hx hne

/-- If `f` is strictly concave on a convex set `I ⊆ ℝ`, then `x ↦ ∑ i, f (x i)` is strictly
Schur-concave on `I^n`. -/
theorem isStrictSchurConcaveOn_sum_of_strictConcaveOn {n : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ I f) :
    IsStrictSchurConcaveOn {x : Fin n → ℝ | ∀ i, x i ∈ I} (fun x ↦ ∑ i, f (x i)) :=
  fun _ _ _ hx hyx hne ↦ hyx.sum_comp_gt_of_strictConcaveOn hf hx hne

/-- For `α ∈ (-∞, 0) ∪ (1, ∞)`, the power-sum functional `x ↦ ∑ i, (x i) ^ α` is strictly
Schur-convex on `[1, ∞)^n`. -/
theorem isStrictSchurConvexOn_rpow_sum {n : ℕ} {α : ℝ} (hα : α < 0 ∨ 1 < α) :
    IsStrictSchurConvexOn {x : Fin n → ℝ | ∀ i, 1 ≤ x i} (fun x ↦ ∑ i, (x i) ^ α) :=
  isStrictSchurConvexOn_sum_of_strictConvexOn (strictConvexOn_rpow_Ici_one hα)

/-- For `α ∈ (0, 1)`, the power-sum functional `x ↦ ∑ i, (x i) ^ α` is strictly Schur-concave on
`[1, ∞)^n`. -/
theorem isStrictSchurConcaveOn_rpow_sum {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsStrictSchurConcaveOn {x : Fin n → ℝ | ∀ i, 1 ≤ x i} (fun x ↦ ∑ i, (x i) ^ α) :=
  isStrictSchurConcaveOn_sum_of_strictConcaveOn (strictConcaveOn_rpow_Ici_one hα0 hα1)

end TestFunctions

/-! ### 2. Multiplicative Karamata wrappers -/

section MultiplicativeKaramata

variable {n : ℕ}

/-- **Multiplicative Karamata inequality (log-convex case):** if `x ≺ y`, `log ∘ f` is convex
on a convex set `I` containing all coordinates of `y`, and `f` is positive on `I`, then
`∏ i, f (x i) ≤ ∏ i, f (y i)`. -/
theorem prod_comp_le_of_log_convexOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (hf : ConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) ≤ ∏ i, f (y i) := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_le_log_iff hpx hpy,
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne']
  exact hxy.sum_comp_le_of_convexOn hf hy

/-- **Multiplicative Karamata inequality (log-concave case):** if `x ≺ y`, `log ∘ f` is concave
on a convex set `I` containing all coordinates of `y`, and `f` is positive on `I`, then
`∏ i, f (y i) ≤ ∏ i, f (x i)`. -/
theorem prod_comp_ge_of_log_concaveOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (hf : ConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (y i) ≤ ∏ i, f (x i) := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_le_log_iff hpy hpx,
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne']
  exact hxy.sum_comp_ge_of_concaveOn hf hy

/-- **Strict multiplicative Karamata inequality (strictly log-convex case):** if `x ≺ y`,
`log ∘ f` is strictly convex on a convex set `I` containing all coordinates of `y`, `f` is positive
on `I`, and `decSort x ≠ decSort y`, then `∏ i, f (x i) < ∏ i, f (y i)`. -/
theorem prod_comp_lt_of_log_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I)
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∏ i, f (x i) < ∏ i, f (y i) := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_lt_log_iff hpx hpy,
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne']
  exact hxy.sum_comp_lt_of_strictConvexOn hf hy hne

/-- **Strict multiplicative Karamata inequality (strictly log-concave case):** if `x ≺ y`,
`log ∘ f` is strictly concave on a convex set `I` containing all coordinates of `y`, `f` is
positive on `I`, and `decSort x ≠ decSort y`, then `∏ i, f (y i) < ∏ i, f (x i)`. -/
theorem prod_comp_gt_of_log_strictConcaveOn {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I)
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∏ i, f (y i) < ∏ i, f (x i) := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_lt_log_iff hpy hpx,
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne']
  exact hxy.sum_comp_gt_of_strictConcaveOn hf hy hne

/-- **Equality characterization for multiplicative Karamata (strictly log-convex case):** if
`x ≺ y`, `log ∘ f` is strictly convex on a convex set `I` containing all coordinates of `y`, and
`f` is positive on `I`, then `∏ i, f (x i) = ∏ i, f (y i)` iff `decSort x = decSort y`. -/
theorem prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ TauCeti.decSort x = TauCeti.decSort y := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_injOn_pos.eq_iff hpx hpy,
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne']
  exact hxy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hy

/-- **Equality characterization for multiplicative Karamata (strictly log-concave case):** if
`x ≺ y`, `log ∘ f` is strictly concave on a convex set `I` containing all coordinates of `y`, and
`f` is positive on `I`, then `∏ i, f (x i) = ∏ i, f (y i)` iff `decSort x = decSort y`. -/
theorem prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ TauCeti.decSort x = TauCeti.decSort y := by
  have hx : ∀ i, x i ∈ I := hxy.mem_of_convex hf.1 hy
  have hpx : 0 < ∏ i, f (x i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hx i)
  have hpy : 0 < ∏ i, f (y i) := Finset.prod_pos fun i _ ↦ hf_pos _ (hy i)
  rw [← Real.log_injOn_pos.eq_iff hpx hpy,
    Real.log_prod fun i _ ↦ (hf_pos _ (hx i)).ne',
    Real.log_prod fun i _ ↦ (hf_pos _ (hy i)).ne']
  exact hxy.sum_comp_eq_iff_decSort_eq_of_strictConcaveOn hf hy

/-- **Permutation-orbit equality characterization for multiplicative Karamata (strictly log-convex
case):** if `x ≺ y`, `log ∘ f` is strictly convex on `I` containing all coordinates of `y`, and
`f` is positive on `I`, then `∏ i, f (x i) = ∏ i, f (y i)` iff `x = y ∘ σ` for some permutation
`σ`. -/
theorem prod_comp_eq_iff_exists_perm_of_log_strictConvexOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  (prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn hxy hf hf_pos hy).trans
    TauCeti.decSort_eq_iff_exists_perm

/-- **Permutation-orbit equality characterization for multiplicative Karamata (strictly log-concave
case):** if `x ≺ y`, `log ∘ f` is strictly concave on `I` containing all coordinates of `y`, and
`f` is positive on `I`, then `∏ i, f (x i) = ∏ i, f (y i)` iff `x = y ∘ σ` for some permutation
`σ`. -/
theorem prod_comp_eq_iff_exists_perm_of_log_strictConcaveOn {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i, y i ∈ I) :
    ∏ i, f (x i) = ∏ i, f (y i) ↔ ∃ σ : Equiv.Perm (Fin n), x = y ∘ σ :=
  (prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn hxy hf hf_pos hy).trans
    TauCeti.decSort_eq_iff_exists_perm

end MultiplicativeKaramata

/-! ### 3. Tail-splitting helpers for fixed pendant count -/

section TailSplitting

private lemma sum_split_castLE {n m : ℕ} (hm : m ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, g i = (∑ i : Fin m, g (Fin.castLE hm i)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), g i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < m) g]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m) =
      Finset.univ.filter fun i : Fin n ↦ m ≤ i.val := by
    ext i; simp [not_lt]
  rw [hbij, Finset.sum_map, hnot]
  rfl

private lemma prod_split_castLE {n m : ℕ} (hm : m ≤ n) (g : Fin n → ℝ) :
    ∏ i : Fin n, g i = (∏ i : Fin m, g (Fin.castLE hm i)) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), g i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < m) g]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb hm) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m) =
      Finset.univ.filter fun i : Fin n ↦ m ≤ i.val := by
    ext i; simp [not_lt]
  rw [hbij, Finset.prod_map, hnot]
  rfl

private lemma sum_comp_decSort {n : ℕ} (f : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ i, f (TauCeti.decSort x i) = ∑ i, f (x i) := by
  have h : (fun i ↦ f (TauCeti.decSort x i)) = (f ∘ x) ∘ Tuple.sortDesc x := by
    ext i; rw [Function.comp_apply, Function.comp_apply, TauCeti.decSort_eq_comp_sortDesc]; rfl
  rw [h]
  exact Equiv.sum_comp (Tuple.sortDesc x) (f ∘ x)

private lemma strictConvexOn_sq : StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2
        = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  simp only [smul_eq_mul]
  linarith

/-- **Prefix-restriction of majorization with equal tails:** if `x ≺ y` on `Fin n` and
`x i = y i` for all indices `i` with `m ≤ i.val` (`m ≤ n`), then the prefix restrictions
`x ∘ Fin.castLE hm` and `y ∘ Fin.castLE hm` satisfy `(x ∘ Fin.castLE hm) ≺ (y ∘ Fin.castLE hm)`. -/
theorem majorizedBy_castLE {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) :
    TauCeti.MajorizedBy (fun i : Fin m ↦ x (Fin.castLE hm i))
      (fun i : Fin m ↦ y (Fin.castLE hm i)) := by
  let x' : Fin m → ℝ := fun i ↦ x (Fin.castLE hm i)
  let y' : Fin m → ℝ := fun i ↦ y (Fin.castLE hm i)
  have hsum : ∑ i : Fin m, x' i = ∑ i : Fin m, y' i := by
    have h1 := sum_split_castLE hm x
    have h2 := sum_split_castLE hm y
    have htail_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), x i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), y i :=
      Finset.sum_congr rfl fun i hi ↦ htail i (Finset.mem_filter.mp hi).2
    linarith [hxy.sum_eq]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, hsum⟩
  let u := TauCeti.decSort x'
  let v := TauCeti.decSort y'
  rcases lt_or_ge k m with hkm | hmk
  · let c : ℝ := v ⟨k, hkm⟩
    let φ : ℝ → ℝ := fun t ↦ max (t - c) 0
    have hφ : ConvexOn ℝ Set.univ φ :=
      ((convexOn_id convex_univ).add_const (-c)).sup (convexOn_const 0 convex_univ)
    have hφ_sum : ∑ i : Fin n, φ (x i) ≤ ∑ i : Fin n, φ (y i) :=
      hxy.sum_comp_le_of_convexOn hφ (fun _ ↦ Set.mem_univ _)
    have hφ_split : ∑ i : Fin m, φ (x' i) ≤ ∑ i : Fin m, φ (y' i) := by
      have h1 := sum_split_castLE hm (fun i ↦ φ (x i))
      have h2 := sum_split_castLE hm (fun i ↦ φ (y i))
      have htail_φ :
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), φ (x i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), φ (y i) :=
        Finset.sum_congr rfl fun i hi ↦ congrArg φ (htail i (Finset.mem_filter.mp hi).2)
      linarith
    have hφ_dec : ∑ i : Fin m, φ (u i) ≤ ∑ i : Fin m, φ (v i) := by
      rwa [sum_comp_decSort φ x', sum_comp_decSort φ y']
    let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.val < k)
    have h_lhs : TauCeti.prefixSum k u - ∑ _i ∈ S, c ≤ ∑ i : Fin m, φ (u i) := by
      have h1 : TauCeti.prefixSum k u - ∑ _i ∈ S, c = ∑ i ∈ S, (u i - c) := by
        rw [Finset.sum_sub_distrib, TauCeti.prefixSum_def]
      have h2 : ∑ i ∈ S, (u i - c) ≤ ∑ i ∈ S, φ (u i) :=
        Finset.sum_le_sum fun i _ ↦ le_max_left _ _
      have h3 : ∑ i ∈ S, φ (u i) ≤ ∑ i : Fin m, φ (u i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun i _ _ ↦ le_max_right _ _
      exact h1.le.trans (h2.trans h3)
    have h_rhs : ∑ i : Fin m, φ (v i) = TauCeti.prefixSum k v - ∑ _i ∈ S, c := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < k)
        (fun i ↦ φ (v i))]
      have h_head : ∑ i ∈ S, φ (v i) = ∑ i ∈ S, (v i - c) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ ⟨k, hkm⟩ := Fin.le_def.mpr (le_of_lt (Finset.mem_filter.mp hi).2)
        have hvc : c ≤ v i := TauCeti.decSort_antitone y' hik
        exact max_eq_left (sub_nonneg.mpr hvc)
      have h_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < k), φ (v i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hki : ⟨k, hkm⟩ ≤ i := Fin.le_def.mpr (not_lt.mp (Finset.mem_filter.mp hi).2)
        have hvc : v i ≤ c := TauCeti.decSort_antitone y' hki
        exact max_eq_right (sub_nonpos.mpr hvc)
      rw [show Finset.univ.filter (fun i : Fin m ↦ i.val < k) = S from rfl, h_head, h_tail,
        add_zero, Finset.sum_sub_distrib, TauCeti.prefixSum_def]
    linarith
  · rw [TauCeti.prefixSum_of_le hmk, TauCeti.prefixSum_of_le hmk,
      TauCeti.sum_decSort, TauCeti.sum_decSort, hsum]

/-- **Tail-insensitive equality of decreasing rearrangements:** if `x ≺ y` on `Fin n` and
`x i = y i` for all `i` with `m ≤ i.val`, then the `Fin m` prefix restrictions have equal
decreasing rearrangements iff `decSort x = decSort y`. -/
theorem decSort_castLE_eq_iff_decSort_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (hxy : TauCeti.MajorizedBy x y) (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) :
    TauCeti.decSort (fun i : Fin m ↦ x (Fin.castLE hm i)) =
        TauCeti.decSort (fun i : Fin m ↦ y (Fin.castLE hm i)) ↔
      TauCeti.decSort x = TauCeti.decSort y := by
  have hxy' := majorizedBy_castLE hm hxy htail
  have h_sq_iff :
      ∑ i : Fin m, (x (Fin.castLE hm i)) ^ 2 = ∑ i : Fin m, (y (Fin.castLE hm i)) ^ 2 ↔
      ∑ i : Fin n, (x i) ^ 2 = ∑ i : Fin n, (y i) ^ 2 := by
    have hx := sum_split_castLE hm (fun i ↦ (x i) ^ 2)
    have hy := sum_split_castLE hm (fun i ↦ (y i) ^ 2)
    have htail_sq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), (x i) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), (y i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [htail i (Finset.mem_filter.mp hi).2]
    constructor <;> intro h <;> linarith
  rw [← hxy'.sum_comp_eq_iff_decSort_eq_of_strictConvexOn strictConvexOn_sq
      (fun _ ↦ Set.mem_univ _),
    ← hxy.sum_comp_eq_iff_decSort_eq_of_strictConvexOn strictConvexOn_sq
      (fun _ ↦ Set.mem_univ _)]
  exact h_sq_iff

private lemma sum_tail_eq_of_tail_eq {n m : ℕ} {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), f (x i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), f (y i) :=
  Finset.sum_congr rfl fun i hi ↦ congrArg f (htail i (Finset.mem_filter.mp hi).2)

private lemma sum_le_iff_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (x i) ≤ ∑ i : Fin n, f (y i) ↔
      ∑ i : Fin m, f (x (Fin.castLE hm i)) ≤ ∑ i : Fin m, f (y (Fin.castLE hm i)) := by
  have hx := sum_split_castLE hm (fun i ↦ f (x i))
  have hy_split := sum_split_castLE hm (fun i ↦ f (y i))
  have htail_eq := sum_tail_eq_of_tail_eq htail f
  constructor <;> intro h <;> linarith

private lemma sum_lt_iff_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (x i) < ∑ i : Fin n, f (y i) ↔
      ∑ i : Fin m, f (x (Fin.castLE hm i)) < ∑ i : Fin m, f (y (Fin.castLE hm i)) := by
  have hx := sum_split_castLE hm (fun i ↦ f (x i))
  have hy_split := sum_split_castLE hm (fun i ↦ f (y i))
  have htail_eq := sum_tail_eq_of_tail_eq htail f
  constructor <;> intro h <;> linarith

private lemma sum_eq_iff_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (x i) = ∑ i : Fin n, f (y i) ↔
      ∑ i : Fin m, f (x (Fin.castLE hm i)) = ∑ i : Fin m, f (y (Fin.castLE hm i)) := by
  have hx := sum_split_castLE hm (fun i ↦ f (x i))
  have hy_split := sum_split_castLE hm (fun i ↦ f (y i))
  have htail_eq := sum_tail_eq_of_tail_eq htail f
  constructor <;> intro h <;> linarith

/-- **Tail-splitting Karamata inequality (convex case):** if `x ≺ y` on `Fin n`, `x i = y i` for
all `i` with `m ≤ i.val`, and `f` is convex on a convex set `I` containing all prefix coordinates
`y (Fin.castLE hm i)`, then `∑ i, f (x i) ≤ ∑ i, f (y i)` without requiring convexity at the
tail values. -/
theorem sum_comp_le_of_convexOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : ConvexOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I) :
    ∑ i : Fin n, f (x i) ≤ ∑ i : Fin n, f (y i) :=
  (sum_le_iff_castLE_of_tail_eq hm htail f).mpr
    ((majorizedBy_castLE hm hxy htail).sum_comp_le_of_convexOn hf hy)

/-- **Tail-splitting Karamata inequality (concave case):** if `x ≺ y` on `Fin n`, `x i = y i` for
all `i` with `m ≤ i.val`, and `f` is concave on a convex set `I` containing all prefix coordinates
`y (Fin.castLE hm i)`, then `∑ i, f (y i) ≤ ∑ i, f (x i)` without requiring concavity at the
tail values. -/
theorem sum_comp_ge_of_concaveOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ} {I : Set ℝ}
    {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : ConcaveOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I) :
    ∑ i : Fin n, f (y i) ≤ ∑ i : Fin n, f (x i) :=
  (sum_le_iff_castLE_of_tail_eq hm (fun i hi ↦ (htail i hi).symm) f).mpr
    ((majorizedBy_castLE hm hxy htail).sum_comp_ge_of_concaveOn hf hy)

/-- **Tail-splitting strict Karamata inequality (strictly convex case).** -/
theorem sum_comp_lt_of_strictConvexOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConvexOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∑ i : Fin n, f (x i) < ∑ i : Fin n, f (y i) := by
  have hne' :
      TauCeti.decSort (fun i : Fin m ↦ x (Fin.castLE hm i)) ≠
        TauCeti.decSort (fun i : Fin m ↦ y (Fin.castLE hm i)) :=
    fun heq ↦ hne ((decSort_castLE_eq_iff_decSort_eq hm hxy htail).mp heq)
  exact (sum_lt_iff_castLE_of_tail_eq hm htail f).mpr
    ((majorizedBy_castLE hm hxy htail).sum_comp_lt_of_strictConvexOn hf hy hne')

/-- **Tail-splitting strict Karamata inequality (strictly concave case).** -/
theorem sum_comp_gt_of_strictConcaveOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConcaveOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∑ i : Fin n, f (y i) < ∑ i : Fin n, f (x i) := by
  have hne' :
      TauCeti.decSort (fun i : Fin m ↦ x (Fin.castLE hm i)) ≠
        TauCeti.decSort (fun i : Fin m ↦ y (Fin.castLE hm i)) :=
    fun heq ↦ hne ((decSort_castLE_eq_iff_decSort_eq hm hxy htail).mp heq)
  exact (sum_lt_iff_castLE_of_tail_eq hm (fun i hi ↦ (htail i hi).symm) f).mpr
    ((majorizedBy_castLE hm hxy htail).sum_comp_gt_of_strictConcaveOn hf hy hne')

/-- **Tail-splitting equality characterization (strictly convex case).** -/
theorem sum_comp_eq_iff_decSort_eq_of_strictConvexOn_tail_eq {n m : ℕ} (hm : m ≤ n)
    {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConvexOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I) :
    ∑ i : Fin n, f (x i) = ∑ i : Fin n, f (y i) ↔
      TauCeti.decSort x = TauCeti.decSort y :=
  (sum_eq_iff_castLE_of_tail_eq hm htail f).trans
    (((majorizedBy_castLE hm hxy htail).sum_comp_eq_iff_decSort_eq_of_strictConvexOn hf hy).trans
      (decSort_castLE_eq_iff_decSort_eq hm hxy htail))

/-- **Tail-splitting equality characterization (strictly concave case).** -/
theorem sum_comp_eq_iff_decSort_eq_of_strictConcaveOn_tail_eq {n m : ℕ} (hm : m ≤ n)
    {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConcaveOn ℝ I f)
    (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I) :
    ∑ i : Fin n, f (x i) = ∑ i : Fin n, f (y i) ↔
      TauCeti.decSort x = TauCeti.decSort y :=
  (sum_eq_iff_castLE_of_tail_eq hm htail f).trans
    (((majorizedBy_castLE hm hxy htail).sum_comp_eq_iff_decSort_eq_of_strictConcaveOn hf hy).trans
      (decSort_castLE_eq_iff_decSort_eq hm hxy htail))

private lemma prod_tail_eq_of_tail_eq {n m : ℕ} {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), f (x i) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ m ≤ i.val), f (y i) :=
  Finset.prod_congr rfl fun i hi ↦ congrArg f (htail i (Finset.mem_filter.mp hi).2)

private lemma prod_le_iff_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ)
    (htail_nn : ∀ i : Fin n, m ≤ i.val → 0 ≤ f (y i))
    (hhead : ∏ i : Fin m, f (x (Fin.castLE hm i)) ≤ ∏ i : Fin m, f (y (Fin.castLE hm i))) :
    ∏ i : Fin n, f (x i) ≤ ∏ i : Fin n, f (y i) := by
  rw [prod_split_castLE hm (fun i ↦ f (x i)), prod_split_castLE hm (fun i ↦ f (y i)),
    prod_tail_eq_of_tail_eq htail f]
  exact mul_le_mul_of_nonneg_right hhead
    (Finset.prod_nonneg fun i hi ↦ htail_nn i (Finset.mem_filter.mp hi).2)

private lemma prod_lt_of_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i))
    (hhead : ∏ i : Fin m, f (x (Fin.castLE hm i)) < ∏ i : Fin m, f (y (Fin.castLE hm i))) :
    ∏ i : Fin n, f (x i) < ∏ i : Fin n, f (y i) := by
  rw [prod_split_castLE hm (fun i ↦ f (x i)), prod_split_castLE hm (fun i ↦ f (y i)),
    prod_tail_eq_of_tail_eq htail f]
  exact mul_lt_mul_of_pos_right hhead
    (Finset.prod_pos fun i hi ↦ htail_pos i (Finset.mem_filter.mp hi).2)

private lemma prod_eq_iff_castLE_of_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (f : ℝ → ℝ)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i)) :
    ∏ i : Fin n, f (x i) = ∏ i : Fin n, f (y i) ↔
      ∏ i : Fin m, f (x (Fin.castLE hm i)) = ∏ i : Fin m, f (y (Fin.castLE hm i)) := by
  rw [prod_split_castLE hm (fun i ↦ f (x i)), prod_split_castLE hm (fun i ↦ f (y i)),
    prod_tail_eq_of_tail_eq htail f,
    mul_left_inj' (Finset.prod_pos fun i hi ↦ htail_pos i (Finset.mem_filter.mp hi).2).ne']

/-- **Tail-splitting multiplicative Karamata inequality (log-convex case):** if `x ≺ y` on `Fin n`,
`x i = y i` for `m ≤ i.val`, `log ∘ f` is convex and `f > 0` on `I` containing the prefix
coordinates of `y`, and `0 ≤ f (y i)` on the tail `m ≤ i.val`, then
`∏ i, f (x i) ≤ ∏ i, f (y i)`. -/
theorem prod_comp_le_of_log_convexOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : ConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_nonneg : ∀ i : Fin n, m ≤ i.val → 0 ≤ f (y i)) :
    ∏ i : Fin n, f (x i) ≤ ∏ i : Fin n, f (y i) :=
  prod_le_iff_castLE_of_tail_eq hm htail f htail_nonneg
    (prod_comp_le_of_log_convexOn (majorizedBy_castLE hm hxy htail) hf hf_pos hy)

/-- **Tail-splitting multiplicative Karamata inequality (log-concave case):** if `x ≺ y` on
`Fin n`, `x i = y i` for `m ≤ i.val`, `log ∘ f` is concave and `f > 0` on `I` containing the
prefix coordinates of `y`, and `0 ≤ f (y i)` on the tail `m ≤ i.val`, then
`∏ i, f (y i) ≤ ∏ i, f (x i)`. -/
theorem prod_comp_ge_of_log_concaveOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : ConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_nonneg : ∀ i : Fin n, m ≤ i.val → 0 ≤ f (y i)) :
    ∏ i : Fin n, f (y i) ≤ ∏ i : Fin n, f (x i) :=
  prod_le_iff_castLE_of_tail_eq hm (fun i hi ↦ (htail i hi).symm) f
    (fun i hi ↦ (htail i hi) ▸ htail_nonneg i hi)
    (prod_comp_ge_of_log_concaveOn (majorizedBy_castLE hm hxy htail) hf hf_pos hy)

/-- **Tail-splitting strict multiplicative Karamata inequality (strictly log-convex case).** -/
theorem prod_comp_lt_of_log_strictConvexOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i))
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∏ i : Fin n, f (x i) < ∏ i : Fin n, f (y i) := by
  have hne' :
      TauCeti.decSort (fun i : Fin m ↦ x (Fin.castLE hm i)) ≠
        TauCeti.decSort (fun i : Fin m ↦ y (Fin.castLE hm i)) :=
    fun heq ↦ hne ((decSort_castLE_eq_iff_decSort_eq hm hxy htail).mp heq)
  exact prod_lt_of_castLE_of_tail_eq hm htail f htail_pos
    (prod_comp_lt_of_log_strictConvexOn (majorizedBy_castLE hm hxy htail) hf hf_pos hy hne')

/-- **Tail-splitting strict multiplicative Karamata inequality (strictly log-concave case).** -/
theorem prod_comp_gt_of_log_strictConcaveOn_tail_eq {n m : ℕ} (hm : m ≤ n) {x y : Fin n → ℝ}
    {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i))
    (hne : TauCeti.decSort x ≠ TauCeti.decSort y) :
    ∏ i : Fin n, f (y i) < ∏ i : Fin n, f (x i) := by
  have hne' :
      TauCeti.decSort (fun i : Fin m ↦ x (Fin.castLE hm i)) ≠
        TauCeti.decSort (fun i : Fin m ↦ y (Fin.castLE hm i)) :=
    fun heq ↦ hne ((decSort_castLE_eq_iff_decSort_eq hm hxy htail).mp heq)
  exact prod_lt_of_castLE_of_tail_eq hm (fun i hi ↦ (htail i hi).symm) f
    (fun i hi ↦ (htail i hi) ▸ htail_pos i hi)
    (prod_comp_gt_of_log_strictConcaveOn (majorizedBy_castLE hm hxy htail) hf hf_pos hy hne')

/-- **Tail-splitting multiplicative equality characterization (strictly log-convex case).** -/
theorem prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn_tail_eq {n m : ℕ} (hm : m ≤ n)
    {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConvexOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i)) :
    ∏ i : Fin n, f (x i) = ∏ i : Fin n, f (y i) ↔
      TauCeti.decSort x = TauCeti.decSort y :=
  (prod_eq_iff_castLE_of_tail_eq hm htail f htail_pos).trans
    ((prod_comp_eq_iff_decSort_eq_of_log_strictConvexOn (majorizedBy_castLE hm hxy htail)
      hf hf_pos hy).trans (decSort_castLE_eq_iff_decSort_eq hm hxy htail))

/-- **Tail-splitting multiplicative equality characterization (strictly log-concave case).** -/
theorem prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn_tail_eq {n m : ℕ} (hm : m ≤ n)
    {x y : Fin n → ℝ} {I : Set ℝ} {f : ℝ → ℝ} (hxy : TauCeti.MajorizedBy x y)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = y i) (hf : StrictConcaveOn ℝ I (Real.log ∘ f))
    (hf_pos : ∀ t ∈ I, 0 < f t) (hy : ∀ i : Fin m, y (Fin.castLE hm i) ∈ I)
    (htail_pos : ∀ i : Fin n, m ≤ i.val → 0 < f (y i)) :
    ∏ i : Fin n, f (x i) = ∏ i : Fin n, f (y i) ↔
      TauCeti.decSort x = TauCeti.decSort y :=
  (prod_eq_iff_castLE_of_tail_eq hm htail f htail_pos).trans
    ((prod_comp_eq_iff_decSort_eq_of_log_strictConcaveOn (majorizedBy_castLE hm hxy htail)
      hf hf_pos hy).trans (decSort_castLE_eq_iff_decSort_eq hm hxy htail))

end TailSplitting

end Papers.arxiv_2103_07705
