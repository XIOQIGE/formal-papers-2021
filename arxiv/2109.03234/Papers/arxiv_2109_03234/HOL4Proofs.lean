module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibault Gauthier, "Learned Provability
   Likelihood for Tactical Search", arXiv:2109.03234v1, https://arxiv.org/abs/2109.03234, DOI:
   https://doi.org/10.4204/EPTCS.342.7. Copyright (c) 2021 Thibault Gauthier,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete HOL4 Theorems Analyzed in the Paper

Lean 4 formalization of the three concrete HOL4 theorems featured as the running example
(Figure 1, `main.tex:306-348`, `412-415`) and in Section 4.1 *Proofs* (`main.tex:667-722`) of
Thibault Gauthier, *Learned Provability Likelihood for Tactical Search* (`arXiv:2109.03234`),
together with exact bridges to canonical Mathlib carriers (`Finset.sum_range_id`, `Metric.diam`,
`Submodule`, and `LinearMap`).

## Main definitions

- `holSum` (`main.tex:414-415`), `realDiameter` (`main.tex:680-683`), `IsRealSubspace`
  (`main.tex:705-710`), and `IsRealLinear` (`main.tex:702`, `717-720`).

## Main results

- **Figure 1 running example (`main.tex:306-348`, `412-415`)**: `running_example_base`,
  `running_example_step`, `running_example_sum`, and `running_example_sum_eq_mathlib`.
- **Section 4.1 singleton diameter (`main.tex:678-698`)**: `realDiameter_empty`,
  `realDiameter_singleton`, `realDiameter_eq_metric_diam`, and `metric_diam_singleton`.
- **Section 4.1 linear image of a subspace (`main.tex:701-721`)**: `isRealLinear_map_zero`,
  `isRealSubspace_image_of_linear`, `isRealSubspace_iff_exists_submodule`,
  `isRealLinear_iff_exists_linearMap`, `submodule_map_image`, and
  `hol4_proofs_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2109_03234

/-! ### Core Definitions (Fig. 1 and Section 4.1) -/

/-- HOL4 `SUM n f = ∑_{x=0}^{x < n} f x` (`main.tex:414-415`). -/
@[expose] def holSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, f x

/-- HOL4 `real_topology` diameter of a set `s ⊆ ℝ` (`main.tex:680-683`): `0` if `s = ∅`, and
otherwise the supremum of `{|x - y| | x ∈ s ∧ y ∈ s}`. -/
@[expose] noncomputable def realDiameter (s : Set ℝ) : ℝ :=
  let _ := Classical.propDecidable (s = ∅)
  if s = ∅ then 0 else sSup { d : ℝ | ∃ x ∈ s, ∃ y ∈ s, d = |x - y| }

/-- HOL4 `real_topology` subspace predicate on `s ⊆ ℝ` (`main.tex:705-710`):
`0 ∈ s`, closed under addition, and closed under real scalar multiplication. -/
@[expose] def IsRealSubspace (s : Set ℝ) : Prop :=
  (0 : ℝ) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) ∧ (∀ c : ℝ, ∀ x ∈ s, c * x ∈ s)

/-- Real linearity predicate `linear f` (`main.tex:702`, `717-720`): additivity and homogeneity
over `ℝ`. -/
@[expose] def IsRealLinear (f : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, f (x + y) = f x + f y) ∧ (∀ c x : ℝ, f (c * x) = c * f x)

/-! ### Figure 1 Running Example (`main.tex:306-348`, `412-415`) -/

/-- Base case produced by `Induct` in Figure 1 (`main.tex:335`):
`2 * SUM (0 + 1) I = 0 * (0 + 1)`. -/
theorem running_example_base : 2 * holSum (0 + 1) id = 0 * (0 + 1) := by
  simp [holSum]

/-- Inductive case produced by `Induct` in Figure 1 (`main.tex:345-348`):
from `2 * SUM (n + 1) I = n * (n + 1)`, deduce
`2 * SUM (n.succ + 1) I = n.succ * (n.succ + 1)`. -/
theorem running_example_step (n : ℕ) (ih : 2 * holSum (n + 1) id = n * (n + 1)) :
    2 * holSum (n.succ + 1) id = n.succ * (n.succ + 1) := by
  have hsplit : holSum (n.succ + 1) id = holSum (n + 1) id + (n + 1) := by
    simp only [holSum, Nat.succ_eq_add_one, Finset.sum_range_succ, id_eq]
  rw [hsplit, mul_add, ih, Nat.succ_eq_add_one]
  ring

/-- Running example goal (`main.tex:306-307`, `413`):
`∀ n : ℕ, 2 * SUM (n + 1) I = n * (n + 1)`, proved by induction matching Figure 1. -/
theorem running_example_sum (n : ℕ) : 2 * holSum (n + 1) id = n * (n + 1) := by
  induction n with
  | zero => exact running_example_base
  | succ k ih => exact running_example_step k ih

/-- Direct equivalence with Mathlib's `Finset.sum_range_id_mul_two`. -/
theorem running_example_sum_eq_mathlib (n : ℕ) :
    2 * holSum (n + 1) id = (∑ i ∈ Finset.range (n + 1), i) * 2 := by
  dsimp only [holSum]
  simp only [id_eq]
  exact mul_comm 2 _

/-! ### Section 4.1 Theorem 1: Diameter of a Singleton (`main.tex:678-698`) -/

/-- By definition (`main.tex:680-683`), the diameter of the empty set is `0`. -/
@[simp] theorem realDiameter_empty : realDiameter ∅ = 0 := by
  simp [realDiameter]

/-- Section 4.1 Theorem 1 (`main.tex:678-698`): `∀ a : ℝ, diameter {a} = 0`, proved via the
paper's case split on emptiness and supremum uniqueness (`REAL_SUP_UNIQUE`). -/
theorem realDiameter_singleton (a : ℝ) : realDiameter {a} = 0 := by
  dsimp only [realDiameter]
  have hne : ({a} : Set ℝ) ≠ ∅ := Set.singleton_ne_empty a
  simp only [hne, ↓reduceIte]
  have hset : { d : ℝ | ∃ x ∈ ({a} : Set ℝ), ∃ y ∈ ({a} : Set ℝ), d = |x - y| } = {0} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, y, rfl, rfl⟩
      simp
    · rintro rfl
      exact ⟨a, rfl, a, rfl, by simp⟩
  rw [hset, csSup_singleton]

/-- On every bounded set `s ⊆ ℝ`, the HOL4 definition `realDiameter s` coincides exactly with
Mathlib's canonical `Metric.diam s`. -/
theorem realDiameter_eq_metric_diam {s : Set ℝ} (hs : Bornology.IsBounded s) :
    realDiameter s = Metric.diam s := by
  by_cases hemp : s = ∅
  · subst hemp
    simp
  · dsimp only [realDiameter]
    simp only [hemp, ↓reduceIte]
    have hne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    let D : Set ℝ := { d : ℝ | ∃ x ∈ s, ∃ y ∈ s, d = |x - y| }
    have hDne : D.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨|x - x|, x, hx, x, hx, rfl⟩
    have hDbdd : BddAbove D := by
      refine ⟨Metric.diam s, ?_⟩
      rintro d ⟨x, hx, y, hy, rfl⟩
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hs hx hy
    refine le_antisymm ?_ ?_
    · refine csSup_le hDne ?_
      rintro d ⟨x, hx, y, hy, rfl⟩
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hs hx hy
    · refine Metric.diam_le_of_forall_dist_le (by
        rcases hne with ⟨x, hx⟩
        have hmem : (0 : ℝ) ∈ D := ⟨x, hx, x, hx, by simp⟩
        exact le_csSup hDbdd hmem) fun x hx y hy ↦ ?_
      have hmem : |x - y| ∈ D := ⟨x, hx, y, hy, rfl⟩
      simpa [Real.dist_eq] using le_csSup hDbdd hmem

/-- Canonical Mathlib singleton diameter theorem (`Metric.diam_singleton`). -/
theorem metric_diam_singleton (a : ℝ) : Metric.diam ({a} : Set ℝ) = 0 :=
  Metric.diam_singleton

/-! ### Section 4.1 Theorem 2: Linear Image of a Subspace (`main.tex:701-721`) -/

/-- Every real-linear map fixes `0` (`main.tex:717`: `REAL_MUL_LZERO, linear`). -/
theorem isRealLinear_map_zero {f : ℝ → ℝ} (hf : IsRealLinear f) : f 0 = 0 := by
  have h := hf.2 0 0
  simpa using h

/-- Section 4.1 Theorem 2 (`main.tex:701-721`):
`∀ f s, (linear f ∧ subspace s) → subspace (IMAGE f s)`, proved following the paper's three-case
splitting on `0 ∈ f '' s`, closure under `+`, and closure under scalar multiplication. -/
theorem isRealSubspace_image_of_linear {f : ℝ → ℝ} {s : Set ℝ}
    (hf : IsRealLinear f) (hs : IsRealSubspace s) :
    IsRealSubspace (f '' s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨0, hs.1, isRealLinear_map_zero hf⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, hs.2.1 x hx y hy, hf.1 x y⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c * x, hs.2.2 c x hx, hf.2 c x⟩

/-- `IsRealSubspace s` holds iff `s` is the carrier of a Mathlib `Submodule ℝ ℝ`. -/
theorem isRealSubspace_iff_exists_submodule (s : Set ℝ) :
    IsRealSubspace s ↔ ∃ S : Submodule ℝ ℝ, (S : Set ℝ) = s := by
  constructor
  · intro hs
    refine ⟨{
      carrier := s
      zero_mem' := hs.1
      add_mem' := fun hx hy ↦ hs.2.1 _ hx _ hy
      smul_mem' := fun c _ hx ↦ hs.2.2 c _ hx }, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S.zero_mem, fun x hx y hy ↦ S.add_mem hx hy, fun c x hx ↦ S.smul_mem c hx⟩

/-- `IsRealLinear f` holds iff `f` is the underlying function of a Mathlib `ℝ →ₗ[ℝ] ℝ`. -/
theorem isRealLinear_iff_exists_linearMap (f : ℝ → ℝ) :
    IsRealLinear f ↔ ∃ L : ℝ →ₗ[ℝ] ℝ, (L : ℝ → ℝ) = f := by
  constructor
  · intro hf
    refine ⟨{
      toFun := f
      map_add' := hf.1
      map_smul' := fun c x ↦ hf.2 c x }, rfl⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L.map_add, fun c x ↦ L.map_smul c x⟩

/-- General Mathlib counterpart for arbitrary real vector spaces: the underlying set of
`S.map f` is `f '' S`. -/
theorem submodule_map_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (S : Submodule ℝ E) :
    ((S.map f : Submodule ℝ F) : Set F) = f '' (S : Set E) := by
  ext y
  exact Submodule.mem_map

/-- Unconditional non-degenerate witness inhabiting `IsRealLinear`, `IsRealSubspace`, and
`realDiameter` on nontrivial objects (`f x = 3 * x`, `s = Set.univ`, and `{0, 5}` of diameter
`5`). -/
theorem hol4_proofs_nonvacuity_witness :
    ∃ (f : ℝ → ℝ) (s : Set ℝ),
      IsRealLinear f ∧
      IsRealSubspace s ∧
      f 1 ≠ 0 ∧
      (1 : ℝ) ∈ s ∧
      IsRealSubspace (f '' s) ∧
      realDiameter ({0, 5} : Set ℝ) = 5 := by
  let f : ℝ → ℝ := fun x ↦ 3 * x
  have hf : IsRealLinear f := ⟨fun x y ↦ by dsimp [f]; ring, fun c x ↦ by dsimp [f]; ring⟩
  have hs : IsRealSubspace (Set.univ : Set ℝ) :=
    ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩
  have hdiam : realDiameter ({0, 5} : Set ℝ) = 5 := by
    have hbdd : Bornology.IsBounded ({0, 5} : Set ℝ) :=
      (Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton (5 : ℝ)) |>.isBounded
    rw [realDiameter_eq_metric_diam hbdd]
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Real.dist_eq]
    · have h := Metric.dist_le_diam_of_mem hbdd (show (0 : ℝ) ∈ ({0, 5} : Set ℝ) by simp)
        (show (5 : ℝ) ∈ ({0, 5} : Set ℝ) by simp)
      simpa [Real.dist_eq] using h
  exact ⟨f, Set.univ, hf, hs, by norm_num [f], trivial,
    isRealSubspace_image_of_linear hf hs, hdiam⟩

end Papers.arxiv_2109_03234

end
