module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Yair Censor, "On
   Componental Operators in Hilbert Space", arXiv:2111.02830, https://arxiv.org/abs/2111.02830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski and Yair Censor,
"On Componental Operators in Hilbert Space", arXiv:2111.02830 (v2),
https://arxiv.org/abs/2111.02830. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Componental Operators in Hilbert Space: Foundations and Nonexpansive Classes

Foundational product-space infrastructure and componental nonexpansive operator theory on `PiLp 2 H`
for Cegielski and Censor, *On Componental Operators in Hilbert Space* (`arXiv:2111.02830v2`,
Section 2 through Subsection 2.1, plus shared product-space primitives):

- **Simplex weights and relative interior**: `MonotoneOperator.simplexWeights` ($\Delta_I$) and the
  relative-interior characterization `MonotoneOperator.mem_intrinsicInterior_simplexWeights_iff`
  for `intrinsicInterior ℝ`.
- **Global relaxations and fixed-point classes**: `MonotoneOperator.relaxOp`,
  `MonotoneOperator.IsRelaxedFirmlyNonexpansiveWith`,
  `MonotoneOperator.IsRelaxedFirmlyNonexpansive`, `MonotoneOperator.IsAveragedOp`,
  `MonotoneOperator.IsCutter`, `MonotoneOperator.IsFixedQuasiNonexpansive`,
  `MonotoneOperator.IsFixedStronglyQuasiNonexpansiveWith`,
  `MonotoneOperator.IsFixedStronglyQuasiNonexpansive`, and
  `MonotoneOperator.IsStrictlyQuasiNonexpansive`.
- **Shared `PiLp 2 H` primitives**: `MonotoneOperator.singleLp`, `MonotoneOperator.updateLp`,
  `MonotoneOperator.componentOp`, `MonotoneOperator.diagOp`, `MonotoneOperator.assembleOp`,
  `MonotoneOperator.cwRelaxOp`, `MonotoneOperator.compFixedPoints`, `MonotoneOperator.compQNESet`,
  `MonotoneOperator.compQNESlice`, and `MonotoneOperator.nonlinDropOp`.
- **Componental nonexpansive, firmly nonexpansive, relaxed firmly nonexpansive, and averaged
  operators**: coordinatewise and single-component classes, `MonotoneOperator.swapPlaneOp`
  separation on `EuclideanSpace ℝ (Fin 2)`, diagonal decomposition, uniform parameter selection,
  the five-way characterization `MonotoneOperator.isCompFirmlyNonexpansive_tfae`, simplex convex
  closure, and componentwise relaxed firm nonexpansiveness of weighted simultaneous operators.

## Main declarations

Unless prefixed otherwise, declarations live in namespace `Papers.arxiv_2111_02830`:

- `simplexWeights`, `convex_simplexWeights`, `isClosed_simplexWeights`, `nonempty_simplexWeights`,
  `mem_intrinsicInterior_simplexWeights_iff`
- `relaxOp`, `relaxOp_eq_smul_add`, `relaxOp_relaxOp`, `fixedPoints_relaxOp`
- `IsRelaxedFirmlyNonexpansiveWith`, `IsRelaxedFirmlyNonexpansive`, `IsAveragedOp`, `IsCutter`,
  `IsFixedQuasiNonexpansive`, `IsFixedStronglyQuasiNonexpansiveWith`,
  `IsFixedStronglyQuasiNonexpansive`, `IsStrictlyQuasiNonexpansive`
- `singleLp`, `updateLp`, `componentOp`, `diagOp`, `assembleOp`, `cwRelaxOp`, `cwRelaxOp_const`,
  `compFixedPoints`, `fixedPoints_eq_iInter_compFixedPoints`, `compQNESet`, `compQNESlice`,
  `nonlinDropOp`
- `IsCompNonexpansive`, `IsCWNonexpansive`, `IsCompFirmlyNonexpansive`, `IsCWFirmlyNonexpansive`,
  `IsCompRelaxedFirmlyNonexpansiveWith`, `IsCompRelaxedFirmlyNonexpansive`,
  `IsCWRelaxedFirmlyNonexpansiveWith`, `IsCWRelaxedFirmlyNonexpansive`,
  `IsCompAveragedWith`, `IsCompAveraged`, `IsCWAveragedWith`, `IsCWAveraged`
- `IsCompFirmlyNonexpansive.isCompNonexpansive`, `IsCWFirmlyNonexpansive.isCWNonexpansive`,
  `IsCWNonexpansive.lipschitzWith_one`, `IsCWFirmlyNonexpansive.isFirmlyNonexpansive`,
  `swapPlaneOp`, `lipschitzWith_one_swapPlaneOp`, `not_isCompNonexpansive_zero_swapPlaneOp`,
  `not_isCompNonexpansive_one_swapPlaneOp`, `not_isCWNonexpansive_swapPlaneOp`
- `IsCompNonexpansive.apply_eq_of_coord_eq`, `IsCompNonexpansive.componentOp_apply_coord`,
  `IsCompNonexpansive.lipschitzWith_one_componentOp`,
  `IsCompFirmlyNonexpansive.isFirmlyNonexpansive_componentOp`,
  `IsCWNonexpansive.eq_diagOp_componentOp`, `isCWNonexpansive_diagOp_iff`,
  `isCWFirmlyNonexpansive_diagOp_iff`
- `isCWAveraged_iff_exists_isCWNonexpansive`, `IsCWAveraged.isAveragedOp`,
  `IsCompRelaxedFirmlyNonexpansiveWith.mono`,
  `isCWRelaxedFirmlyNonexpansive_iff_exists_isCWFirmlyNonexpansive`,
  `IsCWRelaxedFirmlyNonexpansive.isRelaxedFirmlyNonexpansive`
- `isCompFirmlyNonexpansive_tfae`, `isCompFirmlyNonexpansive_iff_forall_relaxOp`,
  `isCompFirmlyNonexpansive_iff_exists_half_add`,
  `isCompFirmlyNonexpansive_iff_isCompAveragedWith_one_half`,
  `isCompFirmlyNonexpansive_sub_id_iff`, `isCompFirmlyNonexpansive_iff_norm_sq_le_sub`
- `isCompFirmlyNonexpansive_sum`, `isCWFirmlyNonexpansive_sum`,
  `isCompRelaxedFirmlyNonexpansiveWith_weighted`,
  `isCompRelaxedFirmlyNonexpansiveWith_nonlinDropOp`,
  `isCWRelaxedFirmlyNonexpansiveWith_nonlinDropOp`,
  `isRelaxedFirmlyNonexpansiveWith_nonlinDropOp`

## Source correspondence

- ``, ``: `PiLp 2 H`, `relaxOp`.
- ``, ``, ``: `IsCompNonexpansive`, `IsCWNonexpansive`,
  `IsCompFirmlyNonexpansive`, `IsCWFirmlyNonexpansive`, `IsCompRelaxedFirmlyNonexpansiveWith`,
  `IsCompRelaxedFirmlyNonexpansive`, `IsCWRelaxedFirmlyNonexpansiveWith`,
  `IsCWRelaxedFirmlyNonexpansive`, `IsCompAveragedWith`, `IsCompAveraged`, `IsCWAveragedWith`,
  `IsCWAveraged`, `IsCWNonexpansive.lipschitzWith_one`,
  `IsCWFirmlyNonexpansive.isFirmlyNonexpansive`, `swapPlaneOp`, `lipschitzWith_one_swapPlaneOp`,
  `not_isCWNonexpansive_swapPlaneOp`.
- ``, ``, ``: `componentOp`,
  `IsCompNonexpansive.apply_eq_of_coord_eq`, `IsCompNonexpansive.componentOp_apply_coord`,
  `IsCompNonexpansive.lipschitzWith_one_componentOp`,
  `IsCompFirmlyNonexpansive.isFirmlyNonexpansive_componentOp`.
- ``, ``: `diagOp`, `IsCWNonexpansive.eq_diagOp_componentOp`,
  `IsCWNonexpansive.lipschitzWith_one_componentOp`, `isCWNonexpansive_diagOp_iff`,
  `isCWFirmlyNonexpansive_diagOp_iff`.
- Corollary 5 after `` (lines 316–349):
  `isCWAveraged_iff_exists_isCWNonexpansive`, `IsCWAveraged.isAveragedOp`,
  `IsCompRelaxedFirmlyNonexpansiveWith.mono`,
  `isCWRelaxedFirmlyNonexpansive_iff_exists_isCWFirmlyNonexpansive`,
  `IsCWRelaxedFirmlyNonexpansive.isRelaxedFirmlyNonexpansive`.
- ``: `isCompFirmlyNonexpansive_tfae`, `isCompFirmlyNonexpansive_iff_forall_relaxOp`,
  `isCompFirmlyNonexpansive_iff_exists_half_add`,
  `isCompFirmlyNonexpansive_iff_isCompAveragedWith_one_half`,
  `isCompFirmlyNonexpansive_sub_id_iff`, `isCompFirmlyNonexpansive_iff_norm_sq_le_sub`.
- Corollary 7 after `` (lines 383–397): `simplexWeights`,
  `isCompFirmlyNonexpansive_sum`, `isCWFirmlyNonexpansive_sum`.
- ``, ``, ``, ``, ``:
  `isCompRelaxedFirmlyNonexpansiveWith_weighted`,
  `isCompRelaxedFirmlyNonexpansiveWith_nonlinDropOp`,
  `isCWRelaxedFirmlyNonexpansiveWith_nonlinDropOp`,
  `isRelaxedFirmlyNonexpansiveWith_nonlinDropOp`.
- Shared primitives for ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``: `IsCutter`, `IsFixedQuasiNonexpansive`,
  `IsFixedStronglyQuasiNonexpansiveWith`, `IsFixedStronglyQuasiNonexpansive`,
  `IsStrictlyQuasiNonexpansive`, `compFixedPoints`, `fixedPoints_eq_iInter_compFixedPoints`,
  `assembleOp`, `cwRelaxOp`, `cwRelaxOp_const`, `compQNESet`, `compQNESlice`,
  `mem_intrinsicInterior_simplexWeights_iff`, `nonlinDropOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02830

open AffineSubspace MonotoneOperator Set Topology WithLp
open scoped InnerProductSpace NNReal

/-! ### Simplex Weights and Relative Interior -/

section SimplexWeights

/-- The standard probability simplex
$\Delta_I = \{w : I \to \mathbb{R} \mid (\forall i,\; 0 \le w_i) \land \sum_i w_i = 1\}$. -/
def simplexWeights (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
theorem simplexWeights_def (I : Type*) [Fintype I] :
    simplexWeights I = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl
@[simp, grind =] theorem mem_simplexWeights_iff {I : Type*} [Fintype I] {w : I → ℝ} :
    w ∈ simplexWeights I ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

/-- The simplex weight set $\Delta_I$ is convex. -/
theorem convex_simplexWeights (I : Type*) [Fintype I] : Convex ℝ (simplexWeights I) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one, hab]

/-- The simplex weight set $\Delta_I$ is closed in `I → ℝ`. -/
theorem isClosed_simplexWeights (I : Type*) [Fintype I] : IsClosed (simplexWeights I) := by
  have h1 : IsClosed {w : I → ℝ | ∀ i, 0 ≤ w i} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact h1.inter (isClosed_eq (by fun_prop) continuous_const)

private lemma single_one_mem_simplexWeights {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Pi.single i (1 : ℝ) ∈ simplexWeights I := by
  refine ⟨fun j ↦ ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hji <;> simp [*]

/-- On any nonempty finite index type `I`, $\Delta_I$ is nonempty. -/
theorem nonempty_simplexWeights (I : Type*) [Fintype I] [Nonempty I] :
    (simplexWeights I).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact ⟨Pi.single i₀ 1, single_one_mem_simplexWeights i₀⟩

private lemma affineSpan_simplexWeights_carrier {I : Type*} [Fintype I] [Nonempty I] :
    (affineSpan ℝ (simplexWeights I) : Set (I → ℝ)) = {u : I → ℝ | ∑ i, u i = 1} := by
  classical
  ext u
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · intro hu
    let sumLM : (I → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i, v i
        map_add' := fun _ _ ↦ Finset.sum_add_distrib
        map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
    let H : AffineSubspace ℝ (I → ℝ) := (affineSpan ℝ {(1 : ℝ)}).comap sumLM.toAffineMap
    have hle : affineSpan ℝ (simplexWeights I) ≤ H := affineSpan_le.mpr fun v hv ↦ by
      change sumLM v ∈ affineSpan ℝ {(1 : ℝ)}; rw [mem_affineSpan_singleton]; exact hv.2
    have huH : u ∈ H := hle hu
    change sumLM u ∈ affineSpan ℝ {(1 : ℝ)} at huH
    rwa [mem_affineSpan_singleton] at huH
  · intro hu
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hp₀ : Pi.single i₀ (1 : ℝ) ∈ affineSpan ℝ (simplexWeights I) :=
      subset_affineSpan ℝ _ (single_one_mem_simplexWeights i₀)
    have hdir : ∀ i : I, Pi.single i (1 : ℝ) - Pi.single i₀ (1 : ℝ) ∈
        (affineSpan ℝ (simplexWeights I)).direction :=
      fun i ↦ vsub_mem_direction (subset_affineSpan ℝ _ (single_one_mem_simplexWeights i)) hp₀
    let v : I → ℝ := ∑ i : I, u i • (Pi.single i (1 : ℝ) - Pi.single i₀ (1 : ℝ))
    have hv : v ∈ (affineSpan ℝ (simplexWeights I)).direction :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (u i) (hdir i)
    have hvadd : v +ᵥ Pi.single i₀ (1 : ℝ) = u := by
      ext j
      simp only [v, vadd_eq_add, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, one_mul]
      rw [sub_add_cancel]; simp [Pi.single_apply]
    rw [← hvadd]
    exact vadd_mem_of_mem_direction hv hp₀

/-- Exact characterization of the relative interior $\mathrm{ri}\,\Delta_I$ (`intrinsicInterior ℝ`):
$w \in \mathrm{ri}\,\Delta_I$ if and only if $w_i > 0$ for all $i \in I$ and $\sum_i w_i = 1$. -/
@[grind =]
theorem mem_intrinsicInterior_simplexWeights_iff {I : Type*} [Fintype I] {w : I → ℝ} :
    w ∈ intrinsicInterior ℝ (simplexWeights I) ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := by
  classical
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · have hempty : simplexWeights I = ∅ := by ext u; simp
    simp [hempty]
  · have : Nonempty I := hNonempty
    rcases subsingleton_or_nontrivial I with hSub | hNontriv
    · obtain ⟨i₀⟩ := hNonempty
      have hsum_one : ∀ u : I → ℝ, ∑ i, u i = u i₀ := fun u ↦
        Finset.sum_eq_single i₀ (fun b _ hb ↦ (hb (Subsingleton.elim b i₀)).elim)
          fun h ↦ (h (Finset.mem_univ i₀)).elim
      have hsing : simplexWeights I = {fun _ ↦ (1 : ℝ)} := by
        ext u
        simp only [mem_simplexWeights_iff, mem_singleton_iff, hsum_one]
        exact ⟨fun ⟨_, h⟩ ↦ funext fun j ↦ by rw [Subsingleton.elim j i₀, h],
          fun h ↦ by subst h; exact ⟨fun _ ↦ zero_le_one, rfl⟩⟩
      rw [hsing, intrinsicInterior_singleton, mem_singleton_iff, hsum_one]
      exact ⟨fun h ↦ by subst h; exact ⟨fun _ ↦ zero_lt_one, rfl⟩,
        fun ⟨_, h⟩ ↦ funext fun j ↦ by rw [Subsingleton.elim j i₀, h]⟩
    · let A := affineSpan ℝ (simplexWeights I)
      have hA : ∀ u : I → ℝ, u ∈ A ↔ ∑ i, u i = 1 := fun u ↦ by
        rw [← SetLike.mem_coe, affineSpan_simplexWeights_carrier, Set.mem_ofPred_eq]
      constructor
      · intro hw
        have hwS : w ∈ simplexWeights I := intrinsicInterior_subset hw
        refine ⟨fun i ↦ ?_, hwS.2⟩
        by_contra! hi_nonpos
        have hwi : w i = 0 := le_antisymm hi_nonpos (hwS.1 i)
        obtain ⟨k, hki⟩ := exists_ne i
        obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hw
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
        let δ : ℝ := ε / 2
        have hδ : 0 < δ := half_pos hε
        let d : I → ℝ := (Pi.single i (1 : ℝ) : I → ℝ) - (Pi.single k (1 : ℝ) : I → ℝ)
        let w' : I → ℝ := (y : I → ℝ) - δ • d
        have hw'A : w' ∈ A := by
          rw [hA]; simp [w', d, Finset.sum_sub_distrib, ← Finset.mul_sum, hwS.2]
        have hdist : dist (⟨w', hw'A⟩ : A) y < ε := by
          rw [Subtype.dist_eq, dist_eq_norm]
          have hsub : w' - (y : I → ℝ) = -(δ • d) := by simp [w']
          rw [hsub, norm_neg]
          have hle : ‖δ • d‖ ≤ δ := by
            rw [pi_norm_le_iff_of_nonneg hδ.le]
            intro j
            simp only [d, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs]
            rcases eq_or_ne j i with rfl | hji
            · simp [hki.symm, abs_of_pos hδ]
            · rcases eq_or_ne j k with rfl | hjk
              · simp [hki, abs_of_pos hδ]
              · simp [hji, hjk, hδ.le]
          exact hle.trans_lt (half_lt_self hε)
        have hw'S : (⟨w', hw'A⟩ : A) ∈ ((↑) ⁻¹' simplexWeights I : Set A) := hball hdist
        have hnonneg : 0 ≤ w' i := hw'S.1 i
        have hw'i : w' i = -δ := by simp [w', d, hwi, hki.symm]
        linarith
      · rintro ⟨hw_pos, hw_sum⟩
        have hwA : w ∈ A := (hA w).mpr hw_sum
        let U : Set (I → ℝ) := {u | ∀ i, 0 < u i}
        have hU_open : IsOpen U := by
          change IsOpen {u : I → ℝ | ∀ i, 0 < u i}
          simpa only [Set.ofPred_forall] using
            isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
        have hpre_open : IsOpen (((↑) : A → (I → ℝ)) ⁻¹' U) :=
          hU_open.preimage continuous_subtype_val
        have hpre_sub : (((↑) : A → (I → ℝ)) ⁻¹' U) ⊆ ((↑) ⁻¹' simplexWeights I : Set A) :=
          fun z hz ↦ ⟨fun i ↦ (hz i).le, (hA z).mp z.2⟩
        exact mem_intrinsicInterior.mpr
          ⟨⟨w, hwA⟩, (hpre_open.subset_interior_iff.mpr hpre_sub) hw_pos, rfl⟩

end SimplexWeights

/-! ### Global Operator Relaxations and Fixed-Point Operator Classes -/

section RelaxOp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The $\lambda$-relaxation $T_\lambda(x) = x + \lambda (T(x) - x)$ of an operator
$T : E \to E$. -/
def relaxOp (lam : ℝ) (T : E → E) (x : E) : E := x + lam • (T x - x)
theorem relaxOp_def (lam : ℝ) (T : E → E) : relaxOp lam T = fun x ↦ x + lam • (T x - x) := rfl
@[simp, grind =] theorem relaxOp_apply (lam : ℝ) (T : E → E) (x : E) :
    relaxOp lam T x = x + lam • (T x - x) := rfl

/-- Affine-combination form $T_\lambda(x) = (1 - \lambda) x + \lambda T(x)$ of `relaxOp`. -/
theorem relaxOp_eq_smul_add (lam : ℝ) (T : E → E) (x : E) :
    relaxOp lam T x = (1 - lam) • x + lam • T x := by rw [relaxOp_apply]; module

@[simp] theorem relaxOp_zero (T : E → E) : relaxOp 0 T = id := by ext x; simp
@[simp] theorem relaxOp_one (T : E → E) : relaxOp 1 T = T := by ext x; simp

/-- Iterated relaxation identity $(T_\beta)_\alpha = T_{\alpha \beta}$. -/
theorem relaxOp_relaxOp (α β : ℝ) (T : E → E) :
    relaxOp α (relaxOp β T) = relaxOp (α * β) T := by
  ext x; simp only [relaxOp_apply, add_sub_cancel_left, smul_smul]

/-- For $\lambda \ne 0$, $x$ is fixed by $T_\lambda$ if and only if $x$ is fixed by $T$. -/
theorem isFixedPt_relaxOp_iff {lam : ℝ} (hlam : lam ≠ 0) {T : E → E} {x : E} :
    Function.IsFixedPt (relaxOp lam T) x ↔ Function.IsFixedPt T x := by
  simp only [Function.IsFixedPt, relaxOp_apply, add_eq_left, smul_eq_zero, hlam, false_or,
    sub_eq_zero]

/-- For $\lambda \ne 0$, $\mathrm{Fix}(T_\lambda) = \mathrm{Fix}(T)$. -/
theorem fixedPoints_relaxOp {lam : ℝ} (hlam : lam ≠ 0) (T : E → E) :
    Function.fixedPoints (relaxOp lam T) = Function.fixedPoints T :=
  Set.ext fun _ ↦ isFixedPt_relaxOp_iff hlam

end RelaxOp

section GlobalNormedClasses

variable {E : Type*} [NormedAddCommGroup E]

/-- An operator $T : E \to E$ is *fixed-point-nonempty quasi-nonexpansive* if
$\mathrm{Fix}(T) \ne \emptyset$ and $T$ is quasi-nonexpansive. -/
def IsFixedQuasiNonexpansive (T : E → E) : Prop :=
  (Function.fixedPoints T).Nonempty ∧ IsQuasiNonexpansive T
theorem isFixedQuasiNonexpansive_def (T : E → E) :
    IsFixedQuasiNonexpansive T = ((Function.fixedPoints T).Nonempty ∧ IsQuasiNonexpansive T) := rfl
@[simp, grind =] theorem isFixedQuasiNonexpansive_iff {T : E → E} :
    IsFixedQuasiNonexpansive T ↔ (Function.fixedPoints T).Nonempty ∧ IsQuasiNonexpansive T :=
  Iff.rfl

/-- An operator $T : E \to E$ is *$\rho$-strongly quasi-nonexpansive with nonempty fixed-point set*
if $\rho > 0$, $\mathrm{Fix}(T) \ne \emptyset$, and $T$ is $\rho$-strongly quasi-nonexpansive. -/
def IsFixedStronglyQuasiNonexpansiveWith (ρ : ℝ) (T : E → E) : Prop :=
  0 < ρ ∧ (Function.fixedPoints T).Nonempty ∧ IsStronglyQuasiNonexpansive ρ T
theorem isFixedStronglyQuasiNonexpansiveWith_def (ρ : ℝ) (T : E → E) :
    IsFixedStronglyQuasiNonexpansiveWith ρ T =
      (0 < ρ ∧ (Function.fixedPoints T).Nonempty ∧ IsStronglyQuasiNonexpansive ρ T) := rfl
@[simp, grind =] theorem isFixedStronglyQuasiNonexpansiveWith_iff {ρ : ℝ} {T : E → E} :
    IsFixedStronglyQuasiNonexpansiveWith ρ T ↔
      0 < ρ ∧ (Function.fixedPoints T).Nonempty ∧ IsStronglyQuasiNonexpansive ρ T := Iff.rfl

/-- An operator $T : E \to E$ is *strongly quasi-nonexpansive with nonempty fixed-point set* if it
satisfies `IsFixedStronglyQuasiNonexpansiveWith ρ T` for some $\rho > 0$. -/
def IsFixedStronglyQuasiNonexpansive (T : E → E) : Prop :=
  ∃ ρ, IsFixedStronglyQuasiNonexpansiveWith ρ T
theorem isFixedStronglyQuasiNonexpansive_def (T : E → E) :
    IsFixedStronglyQuasiNonexpansive T = ∃ ρ, IsFixedStronglyQuasiNonexpansiveWith ρ T := rfl
@[simp, grind =] theorem isFixedStronglyQuasiNonexpansive_iff {T : E → E} :
    IsFixedStronglyQuasiNonexpansive T ↔ ∃ ρ, IsFixedStronglyQuasiNonexpansiveWith ρ T := Iff.rfl

/-- An operator $T : E \to E$ is *strictly quasi-nonexpansive* if $\mathrm{Fix}(T) \ne \emptyset$
and $\|T(x) - z\| < \|x - z\|$ for all $x \notin \mathrm{Fix}(T)$ and $z \in \mathrm{Fix}(T)$. -/
def IsStrictlyQuasiNonexpansive (T : E → E) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x ∉ Function.fixedPoints T, ∀ z ∈ Function.fixedPoints T, ‖T x - z‖ < ‖x - z‖
theorem isStrictlyQuasiNonexpansive_def (T : E → E) :
    IsStrictlyQuasiNonexpansive T = ((Function.fixedPoints T).Nonempty ∧
      ∀ x ∉ Function.fixedPoints T, ∀ z ∈ Function.fixedPoints T, ‖T x - z‖ < ‖x - z‖) := rfl
@[simp, grind =] theorem isStrictlyQuasiNonexpansive_iff {T : E → E} :
    IsStrictlyQuasiNonexpansive T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x ∉ Function.fixedPoints T, ∀ z ∈ Function.fixedPoints T, ‖T x - z‖ < ‖x - z‖ := Iff.rfl

/-- Every strictly quasi-nonexpansive operator is fixed-point-nonempty quasi-nonexpansive. -/
theorem IsStrictlyQuasiNonexpansive.isFixedQuasiNonexpansive {T : E → E}
    (hT : IsStrictlyQuasiNonexpansive T) : IsFixedQuasiNonexpansive T := by
  refine ⟨hT.1, fun x z hz ↦ ?_⟩
  by_cases hx : x ∈ Function.fixedPoints T
  · rw [Function.mem_fixedPoints_iff.mp hx]
  · exact (hT.2 x hx z hz).le

/-- Every $\rho$-strongly quasi-nonexpansive operator with nonempty fixed-point set is strictly
quasi-nonexpansive. -/
theorem IsFixedStronglyQuasiNonexpansiveWith.isStrictlyQuasiNonexpansive {ρ : ℝ} {T : E → E}
    (hT : IsFixedStronglyQuasiNonexpansiveWith ρ T) : IsStrictlyQuasiNonexpansive T := by
  obtain ⟨hρ, hfix, hsqne⟩ := hT
  refine ⟨hfix, fun x hx z hz ↦ ?_⟩
  have hne : x - T x ≠ 0 := fun h ↦ hx (sub_eq_zero.mp h).symm
  have hpos : 0 < ρ * ‖x - T x‖ ^ 2 := mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hsq : ‖T x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by linarith [hsqne x z hz]
  by_contra! hle
  linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]

end GlobalNormedClasses

section GlobalInnerProductClasses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator $T : E \to E$ is *$\lambda$-relaxed firmly nonexpansive* if $\lambda \in [0, 2]$ and
$T = U_\lambda$ for some firmly nonexpansive operator $U : E \to E$. -/
def IsRelaxedFirmlyNonexpansiveWith (lam : ℝ) (T : E → E) : Prop :=
  lam ∈ Set.Icc 0 2 ∧ ∃ U : E → E, IsFirmlyNonexpansive U ∧ T = relaxOp lam U
theorem isRelaxedFirmlyNonexpansiveWith_def (lam : ℝ) (T : E → E) :
    IsRelaxedFirmlyNonexpansiveWith lam T =
      (lam ∈ Set.Icc 0 2 ∧ ∃ U : E → E, IsFirmlyNonexpansive U ∧ T = relaxOp lam U) := rfl
@[simp, grind =] theorem isRelaxedFirmlyNonexpansiveWith_iff {lam : ℝ} {T : E → E} :
    IsRelaxedFirmlyNonexpansiveWith lam T ↔
      lam ∈ Set.Icc 0 2 ∧ ∃ U : E → E, IsFirmlyNonexpansive U ∧ T = relaxOp lam U := Iff.rfl

/-- An operator $T : E \to E$ is *relaxed firmly nonexpansive* if it is $\lambda$-relaxed firmly
nonexpansive for some $\lambda \in [0, 2]$. -/
def IsRelaxedFirmlyNonexpansive (T : E → E) : Prop :=
  ∃ lam, IsRelaxedFirmlyNonexpansiveWith lam T
theorem isRelaxedFirmlyNonexpansive_def (T : E → E) :
    IsRelaxedFirmlyNonexpansive T = ∃ lam, IsRelaxedFirmlyNonexpansiveWith lam T := rfl
@[simp, grind =] theorem isRelaxedFirmlyNonexpansive_iff {T : E → E} :
    IsRelaxedFirmlyNonexpansive T ↔ ∃ lam, IsRelaxedFirmlyNonexpansiveWith lam T := Iff.rfl

/-- An operator $T : E \to E$ is *averaged* if it is $\alpha$-averaged for some
$\alpha \in (0, 1)$. -/
def IsAveragedOp (T : E → E) : Prop := ∃ α, IsAveraged α T
theorem isAveragedOp_def (T : E → E) : IsAveragedOp T = ∃ α, IsAveraged α T := rfl
@[simp, grind =] theorem isAveragedOp_iff {T : E → E} :
    IsAveragedOp T ↔ ∃ α, IsAveraged α T := Iff.rfl

/-- An operator $T : E \to E$ is a *cutter* if $\mathrm{Fix}(T) \ne \emptyset$ and
$\langle x - T(x), z - T(x) \rangle \le 0$ for all $x \in E$ and $z \in \mathrm{Fix}(T)$. -/
def IsCutter (T : E → E) : Prop :=
  (Function.fixedPoints T).Nonempty ∧
    ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0
theorem isCutter_def (T : E → E) :
    IsCutter T = ((Function.fixedPoints T).Nonempty ∧
      ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0) := rfl
@[simp, grind =] theorem isCutter_iff {T : E → E} :
    IsCutter T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x, ∀ z ∈ Function.fixedPoints T, ⟪x - T x, z - T x⟫_ℝ ≤ 0 := Iff.rfl

/-- Any $\beta$-relaxation of a $1$-Lipschitz operator with $\beta \in [0, 1]$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_relaxOp_of_mem_Icc {U : E → E} (hU : LipschitzWith 1 U) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) : LipschitzWith 1 (relaxOp β U) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsub : relaxOp β U x - relaxOp β U y = (1 - β) • (x - y) + β • (U x - U y) := by
    simp only [relaxOp_apply]; module
  have hUxy : ‖U x - U y‖ ≤ ‖x - y‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; simpa using hU.dist_le_mul x y
  calc ‖relaxOp β U x - relaxOp β U y‖
      ≤ ‖(1 - β) • (x - y)‖ + ‖β • (U x - U y)‖ := by rw [hsub]; exact norm_add_le _ _
    _ = (1 - β) * ‖x - y‖ + β * ‖U x - U y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ.2),
          Real.norm_of_nonneg hβ.1]
    _ ≤ (1 - β) * ‖x - y‖ + β * ‖x - y‖ := by
        linarith [mul_le_mul_of_nonneg_left hUxy hβ.1]
    _ = ‖x - y‖ := by ring

/-- Any $\beta$-relaxation of a firmly nonexpansive operator with $\beta \in [0, 1]$ is firmly
nonexpansive. -/
theorem isFirmlyNonexpansive_relaxOp_of_mem_Icc {U : E → E} (hU : IsFirmlyNonexpansive U)
    {β : ℝ} (hβ : β ∈ Set.Icc 0 1) : IsFirmlyNonexpansive (relaxOp β U) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff] at hU ⊢
  intro x y
  have hsub : relaxOp β U x - relaxOp β U y = (1 - β) • (x - y) + β • (U x - U y) := by
    simp only [relaxOp_apply]; module
  rw [one_mul, hsub, norm_one_sub_smul_add_smul_sq, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 : ‖U x - U y‖ ^ 2 ≤ ⟪U x - U y, x - y⟫_ℝ := by simpa using hU x y
  have h2 : 0 ≤ β * (1 - β) * ‖(x - y) - (U x - U y)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)) (sq_nonneg _)
  have h3 : β * ‖U x - U y‖ ^ 2 ≤ β * ⟪U x - U y, x - y⟫_ℝ :=
    mul_le_mul_of_nonneg_left h1 hβ.1
  linarith

end GlobalInnerProductClasses

/-! ### Shared `PiLp 2 H` Componental Infrastructure -/

section PiLpPure

variable {J : Type*} {H : J → Type*}

/-- Coordinate update on `PiLp 2 H` replacing coordinate `j` of `x` by `u` without `[DecidableEq J]`
in public signatures. -/
noncomputable def updateLp (x : PiLp 2 H) (j : J) (u : H j) : PiLp 2 H := by
  classical exact toLp 2 (Function.update x.ofLp j u)
@[simp, grind =] theorem updateLp_same (x : PiLp 2 H) (j : J) (u : H j) :
    updateLp x j u j = u := by classical exact Function.update_self j u x.ofLp
@[simp, grind =] theorem updateLp_of_ne (x : PiLp 2 H) {j k : J} (h : k ≠ j) (u : H j) :
    updateLp x j u k = x k := by classical exact Function.update_of_ne h u x.ofLp
@[simp] theorem updateLp_self (x : PiLp 2 H) (j : J) : updateLp x j (x j) = x := by
  ext k; rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- Diagonal (decoupled) operator $x \mapsto (U_j(x_j))_{j \in J}$ on `PiLp 2 H`. -/
def diagOp (U : ∀ j, H j → H j) (x : PiLp 2 H) : PiLp 2 H := toLp 2 (fun j ↦ U j (x j))
theorem diagOp_def (U : ∀ j, H j → H j) : diagOp U = fun x ↦ toLp 2 (fun j ↦ U j (x j)) := rfl
@[simp, grind =] theorem diagOp_apply (U : ∀ j, H j → H j) (x : PiLp 2 H) (j : J) :
    diagOp U x j = U j (x j) := rfl
@[simp] theorem diagOp_id : diagOp (fun _ : J ↦ id) = (id : PiLp 2 H → PiLp 2 H) := rfl

/-- Assembled operator $x \mapsto ((S_j(x))_j)_{j \in J}$ selecting the $j$-th component from
$S_j : \mathcal{H} \to \mathcal{H}$. -/
def assembleOp (S : J → PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H :=
  toLp 2 (fun j ↦ S j x j)
theorem assembleOp_def (S : J → PiLp 2 H → PiLp 2 H) :
    assembleOp S = fun x ↦ toLp 2 (fun j ↦ S j x j) := rfl
@[simp, grind =] theorem assembleOp_apply (S : J → PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (j : J) :
    assembleOp S x j = S j x j := rfl
@[simp] theorem assembleOp_const (T : PiLp 2 H → PiLp 2 H) : assembleOp (fun _ ↦ T) = T := rfl

/-- The $j$-th componental fixed-point set
$\mathrm{Fix}^j T = \{z \in \mathcal{H} \mid (T(z))_j = z_j\}$. -/
def compFixedPoints (j : J) (T : PiLp 2 H → PiLp 2 H) : Set (PiLp 2 H) := {z | T z j = z j}
theorem compFixedPoints_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    compFixedPoints j T = {z | T z j = z j} := rfl
@[simp, grind =] theorem mem_compFixedPoints_iff {j : J} {T : PiLp 2 H → PiLp 2 H} {z : PiLp 2 H} :
    z ∈ compFixedPoints j T ↔ T z j = z j := Iff.rfl

/-- Decomposition $\mathrm{Fix}(T) = \bigcap_{j \in J} \mathrm{Fix}^j T$. -/
theorem fixedPoints_eq_iInter_compFixedPoints (T : PiLp 2 H → PiLp 2 H) :
    Function.fixedPoints T = ⋂ j, compFixedPoints j T := by
  ext z; simp [Function.IsFixedPt, PiLp.ext_iff]

/-- Every global fixed point of $T$ belongs to $\mathrm{Fix}^j T$ for each coordinate $j$. -/
theorem mem_compFixedPoints_of_mem_fixedPoints {T : PiLp 2 H → PiLp 2 H} {z : PiLp 2 H}
    (hz : z ∈ Function.fixedPoints T) (j : J) : z ∈ compFixedPoints j T := by
  rw [fixedPoints_eq_iInter_compFixedPoints, mem_iInter] at hz; exact hz j

/-- Coordinate membership in $\mathrm{Fix}^j(\mathrm{diagOp}\,U)$ reduces to $\mathrm{Fix}(U_j)$. -/
@[grind =] theorem mem_compFixedPoints_diagOp_iff {j : J} {U : ∀ k, H k → H k}
    {z : PiLp 2 H} : z ∈ compFixedPoints j (diagOp U) ↔ z j ∈ Function.fixedPoints (U j) := Iff.rfl

/-- Fixed-point set of `diagOp U` as the product of the coordinate fixed-point sets
$\mathrm{Fix}(U_j)$. -/
theorem fixedPoints_diagOp (U : ∀ j, H j → H j) :
    Function.fixedPoints (diagOp U) = {z | ∀ j, z j ∈ Function.fixedPoints (U j)} := by
  rw [fixedPoints_eq_iInter_compFixedPoints]; ext z; simp [Function.IsFixedPt]

@[simp, grind =] theorem compFixedPoints_assembleOp (j : J) (S : J → PiLp 2 H → PiLp 2 H) :
    compFixedPoints j (assembleOp S) = compFixedPoints j (S j) := rfl

end PiLpPure

section PiLpZero

variable {J : Type*} {H : J → Type*} [∀ j, Zero (H j)]

/-- Coordinate injection sending $u \in H_j$ to the vector in `PiLp 2 H` equal to $u$ at `j` and $0$
elsewhere, without `[DecidableEq J]` in public signatures. -/
noncomputable def singleLp (j : J) (u : H j) : PiLp 2 H := by classical exact PiLp.single 2 j u
@[simp, grind =] theorem singleLp_same (j : J) (u : H j) : singleLp j u j = u := by
  classical exact PiLp.single_eq_same 2 j u
@[simp, grind =] theorem singleLp_of_ne {j k : J} (h : k ≠ j) (u : H j) :
    singleLp j u k = 0 := by classical exact PiLp.single_eq_of_ne 2 h u

/-- The $j$-th induced coordinate operator $T^j : H_j \to H_j$, defined by
$T^j(u) = (T(\mathrm{singleLp}(j, u)))_j$. -/
noncomputable def componentOp (T : PiLp 2 H → PiLp 2 H) (j : J) (u : H j) : H j :=
  T (singleLp j u) j
theorem componentOp_def (T : PiLp 2 H → PiLp 2 H) (j : J) :
    componentOp T j = fun u ↦ T (singleLp j u) j := rfl
theorem componentOp_apply (T : PiLp 2 H → PiLp 2 H) (j : J) (u : H j) :
    componentOp T j u = T (singleLp j u) j := rfl
@[simp, grind =] theorem componentOp_id (j : J) :
    componentOp (id : PiLp 2 H → PiLp 2 H) j = id := by ext u; simp [componentOp_apply]
@[simp, grind =] theorem componentOp_diagOp (U : ∀ k, H k → H k) (j : J) :
    componentOp (diagOp U) j = U j := by ext u; simp [componentOp_apply]

end PiLpZero

section PiLpModule

variable {J : Type*} {H : J → Type*} [∀ j, AddCommGroup (H j)] [∀ j, Module ℝ (H j)]

/-- Componentwise relaxation $T_y(x) = (x_j + y_j ((T(x))_j - x_j))_{j \in J}$ with coordinate
relaxation vector $y : J \to \mathbb{R}$. -/
def cwRelaxOp (y : J → ℝ) (T : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H :=
  toLp 2 (fun j ↦ x j + y j • (T x j - x j))
theorem cwRelaxOp_def (y : J → ℝ) (T : PiLp 2 H → PiLp 2 H) :
    cwRelaxOp y T = fun x ↦ toLp 2 (fun j ↦ x j + y j • (T x j - x j)) := rfl
@[simp, grind =] theorem cwRelaxOp_apply (y : J → ℝ) (T : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H)
    (j : J) : cwRelaxOp y T x j = x j + y j • (T x j - x j) := rfl

/-- Affine-combination coordinate formula $(T_y(x))_j = (1 - y_j) x_j + y_j (T(x))_j$. -/
theorem cwRelaxOp_apply_eq_smul_add (y : J → ℝ) (T : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H)
    (j : J) : cwRelaxOp y T x j = (1 - y j) • x j + y j • T x j := by rw [cwRelaxOp_apply]; module

/-- Constant-parameter componentwise relaxation coincides with global $\lambda$-relaxation. -/
@[simp] theorem cwRelaxOp_const (lam : ℝ) (T : PiLp 2 H → PiLp 2 H) :
    cwRelaxOp (fun _ ↦ lam) T = relaxOp lam T := by ext x j; rfl
@[simp] theorem cwRelaxOp_zero (T : PiLp 2 H → PiLp 2 H) : cwRelaxOp 0 T = id := by ext x j; simp
@[simp] theorem cwRelaxOp_one (T : PiLp 2 H → PiLp 2 H) : cwRelaxOp 1 T = T := by ext x j; simp

/-- Iterated componentwise relaxation $(T_\beta)_\alpha = T_{\alpha \beta}$. -/
theorem cwRelaxOp_cwRelaxOp (α β : J → ℝ) (T : PiLp 2 H → PiLp 2 H) :
    cwRelaxOp α (cwRelaxOp β T) = cwRelaxOp (α * β) T := by
  ext x j; simp only [cwRelaxOp_apply, Pi.mul_apply, add_sub_cancel_left, smul_smul]

@[simp, grind =] theorem componentOp_relaxOp (lam : ℝ) (T : PiLp 2 H → PiLp 2 H) (j : J) :
    componentOp (relaxOp lam T) j = relaxOp lam (componentOp T j) := by
  ext u
  change singleLp j u j + lam • (T (singleLp j u) j - singleLp j u j) =
    u + lam • (T (singleLp j u) j - u)
  rw [singleLp_same]
@[simp, grind =] theorem componentOp_cwRelaxOp (y : J → ℝ) (T : PiLp 2 H → PiLp 2 H) (j : J) :
    componentOp (cwRelaxOp y T) j = relaxOp (y j) (componentOp T j) := by
  ext u
  simp only [componentOp_apply, cwRelaxOp_apply, relaxOp_apply, singleLp_same]

/-- When $y_j \ne 0$, the $j$-th componental fixed-point set of $T_y$ equals $\mathrm{Fix}^j T$. -/
theorem compFixedPoints_cwRelaxOp {y : J → ℝ} {j : J} (hy : y j ≠ 0) (T : PiLp 2 H → PiLp 2 H) :
    compFixedPoints j (cwRelaxOp y T) = compFixedPoints j T := by
  ext z
  simp only [mem_compFixedPoints_iff, cwRelaxOp_apply, add_eq_left, smul_eq_zero, hy, false_or,
    sub_eq_zero]

/-- When $y_j \ne 0$ for all $j \in J$, $\mathrm{Fix}(T_y) = \mathrm{Fix}(T)$. -/
theorem fixedPoints_cwRelaxOp {y : J → ℝ} (hy : ∀ j, y j ≠ 0) (T : PiLp 2 H → PiLp 2 H) :
    Function.fixedPoints (cwRelaxOp y T) = Function.fixedPoints T := by
  simp_rw [fixedPoints_eq_iInter_compFixedPoints, fun j ↦ compFixedPoints_cwRelaxOp (hy j) T]

/-- Nonlinear diagonally-relaxed simultaneous operator with component-dependent weights
$(T(x))_j = x_j + \lambda_j \sum_{i \in I} w_{ij} ((T_i(x))_j - x_j)$. -/
def nonlinDropOp {I : Type*} [Fintype I] (w : I → J → ℝ) (lam : J → ℝ)
    (T : I → PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) : PiLp 2 H :=
  toLp 2 (fun j ↦ x j + lam j • ∑ i, w i j • (T i x j - x j))
theorem nonlinDropOp_def {I : Type*} [Fintype I] (w : I → J → ℝ) (lam : J → ℝ)
    (T : I → PiLp 2 H → PiLp 2 H) :
    nonlinDropOp w lam T =
      fun x ↦ toLp 2 (fun j ↦ x j + lam j • ∑ i, w i j • (T i x j - x j)) := rfl
@[simp, grind =] theorem nonlinDropOp_apply {I : Type*} [Fintype I] (w : I → J → ℝ) (lam : J → ℝ)
    (T : I → PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (j : J) :
    nonlinDropOp w lam T x j = x j + lam j • ∑ i, w i j • (T i x j - x j) := rfl

end PiLpModule

/-! ### Componental Quasi-Nonexpansive Sets and Componental Nonexpansive Operators -/

section PiLpNormed

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- The $j$-th componental quasi-nonexpansive set
$F^j(T) = \{z \in \mathcal{H} \mid \forall x,\; \|(T(x))_j - z_j\|_j \le \|x_j - z_j\|_j\}$. -/
def compQNESet (j : J) (T : PiLp 2 H → PiLp 2 H) : Set (PiLp 2 H) :=
  {z | ∀ x, ‖T x j - z j‖ ≤ ‖x j - z j‖}
theorem compQNESet_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    compQNESet j T = {z | ∀ x, ‖T x j - z j‖ ≤ ‖x j - z j‖} := rfl
@[simp, grind =] theorem mem_compQNESet_iff {j : J} {T : PiLp 2 H → PiLp 2 H} {z : PiLp 2 H} :
    z ∈ compQNESet j T ↔ ∀ x, ‖T x j - z j‖ ≤ ‖x j - z j‖ := Iff.rfl

/-- The $j$-th coordinate quasi-nonexpansive slice
$F_j(T) = \{u \in H_j \mid \forall x,\; \|(T(x))_j - u\|_j \le \|x_j - u\|_j\}$. -/
def compQNESlice (j : J) (T : PiLp 2 H → PiLp 2 H) : Set (H j) :=
  {z_j | ∀ x, ‖T x j - z_j‖ ≤ ‖x j - z_j‖}
theorem compQNESlice_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    compQNESlice j T = {z_j | ∀ x, ‖T x j - z_j‖ ≤ ‖x j - z_j‖} := rfl
@[simp, grind =] theorem mem_compQNESlice_iff {j : J} {T : PiLp 2 H → PiLp 2 H} {u : H j} :
    u ∈ compQNESlice j T ↔ ∀ x, ‖T x j - u‖ ≤ ‖x j - u‖ := Iff.rfl

/-- Membership equivalence $z \in F^j(T) \iff z_j \in F_j(T)$. -/
theorem mem_compQNESet_iff_mem_compQNESlice {j : J} {T : PiLp 2 H → PiLp 2 H} {z : PiLp 2 H} :
    z ∈ compQNESet j T ↔ z j ∈ compQNESlice j T := Iff.rfl

/-- Every point of $F^j(T)$ belongs to $\mathrm{Fix}^j T$. -/
theorem compQNESet_subset_compFixedPoints (j : J) (T : PiLp 2 H → PiLp 2 H) :
    compQNESet j T ⊆ compFixedPoints j T := fun z hz ↦ by
  have h := hz z; rw [sub_self, norm_zero] at h; exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$j$-nonexpansive* ($j$-NE) if
$\|(T(x))_j - (T(y))_j\|_j \le \|x_j - y_j\|_j$ for all $x, y \in \mathcal{H}$. -/
def IsCompNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ x y, ‖T x j - T y j‖ ≤ ‖x j - y j‖
theorem isCompNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompNonexpansive j T = ∀ x y, ‖T x j - T y j‖ ≤ ‖x j - y j‖ := rfl
@[simp, grind =] theorem isCompNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompNonexpansive j T ↔ ∀ x y, ‖T x j - T y j‖ ≤ ‖x j - y j‖ := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *componentwise nonexpansive* (CW-NE) if it is
$j$-nonexpansive for every coordinate $j \in J$. -/
def IsCWNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompNonexpansive j T
theorem isCWNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWNonexpansive T = ∀ j, IsCompNonexpansive j T := rfl
@[simp, grind =] theorem isCWNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWNonexpansive T ↔ ∀ j, IsCompNonexpansive j T := Iff.rfl

/-- If $T$ is $j$-nonexpansive, then $x_j = y_j$ implies $(T(x))_j = (T(y))_j$. -/
theorem IsCompNonexpansive.apply_eq_of_coord_eq {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) {x y : PiLp 2 H} (hxy : x j = y j) :
    T x j = T y j := by
  have h := hT x y; rw [hxy, sub_self, norm_zero] at h; exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- If $T$ is $j$-nonexpansive, $T^j(x_j) = (T(x))_j$ for all $x \in \mathcal{H}$. -/
theorem IsCompNonexpansive.componentOp_apply_coord {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) (x : PiLp 2 H) :
    componentOp T j (x j) = T x j := by
  rw [componentOp_apply]; exact hT.apply_eq_of_coord_eq (singleLp_same j (x j))

/-- If $T$ is $j$-nonexpansive, its $j$-th induced coordinate operator $T^j : H_j \to H_j$ is
$1$-Lipschitz. -/
theorem IsCompNonexpansive.lipschitzWith_one_componentOp {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) : LipschitzWith 1 (componentOp T j) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, componentOp_apply, componentOp_apply]
  simpa using hT (singleLp j u) (singleLp j v)

/-- Every componentwise nonexpansive operator $T$ decomposes diagonally as
$T(x) = (T^j(x_j))_{j \in J}$. -/
theorem IsCWNonexpansive.eq_diagOp_componentOp {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWNonexpansive T) (x : PiLp 2 H) :
    T x = diagOp (componentOp T) x := by ext j; exact ((hT j).componentOp_apply_coord x).symm

/-- For a componentwise nonexpansive operator $T$, every $T^j : H_j \to H_j$ is $1$-Lipschitz. -/
theorem IsCWNonexpansive.lipschitzWith_one_componentOp {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWNonexpansive T) (j : J) : LipschitzWith 1 (componentOp T j) :=
  (hT j).lipschitzWith_one_componentOp

/-- A diagonal operator `diagOp U` is $j$-nonexpansive if and only if $U_j$ is $1$-Lipschitz. -/
theorem isCompNonexpansive_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompNonexpansive j (diagOp U) ↔ LipschitzWith 1 (U j) := by
  refine ⟨fun h ↦ by simpa using h.lipschitzWith_one_componentOp, fun h x y ↦ ?_⟩
  rw [diagOp_apply, diagOp_apply, ← dist_eq_norm, ← dist_eq_norm]
  simpa using h.dist_le_mul (x j) (y j)

/-- A diagonal operator `diagOp U` is componentwise nonexpansive if and only if every
$U_j : H_j \to H_j$ is $1$-Lipschitz. -/
theorem isCWNonexpansive_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWNonexpansive (diagOp U) ↔ ∀ j, LipschitzWith 1 (U j) :=
  forall_congr' fun _ ↦ isCompNonexpansive_diagOp_iff

end PiLpNormed

section PiLpFintypeNormed

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Norm preservation of `singleLp`: $\| \mathrm{singleLp}(j, u) \| = \|u\|_j$. -/
@[simp] theorem norm_singleLp (j : J) (u : H j) : ‖singleLp j u‖ = ‖u‖ := by
  have hsq : ‖singleLp j u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 H]
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ j)).elim)).trans (by simp)
    rw [singleLp_of_ne hkj, norm_zero, sq, zero_mul]
  have habs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at habs

/-- Every componentwise nonexpansive operator on `PiLp 2 H` is globally $1$-Lipschitz. -/
theorem IsCWNonexpansive.lipschitzWith_one {T : PiLp 2 H → PiLp 2 H} (hT : IsCWNonexpansive T) :
    LipschitzWith 1 T := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 H, PiLp.norm_sq_eq_of_L2 H]
    exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hT j x y) 2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

end PiLpFintypeNormed

/-! ### Coordinate Swap Separation Example on $\mathbb{R}^2$ -/

section SwapPlaneExample

/-- The coordinate-swap operator $(x_0, x_1) \mapsto (x_1, x_0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def swapPlaneOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![x 1, x 0]
theorem swapPlaneOp_def :
    swapPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦ toLp 2 ![x 1, x 0] := rfl
@[simp, grind =] theorem swapPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    swapPlaneOp x 0 = x 1 := rfl
@[simp, grind =] theorem swapPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    swapPlaneOp x 1 = x 0 := rfl

/-- The coordinate-swap operator on $\mathbb{R}^2$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_swapPlaneOp : LipschitzWith 1 swapPlaneOp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖swapPlaneOp x - swapPlaneOp y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, swapPlaneOp_apply_zero, swapPlaneOp_apply_one]; ring
  exact le_of_eq (by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h)

/-- The coordinate-swap operator on $\mathbb{R}^2$ is not $0$-nonexpansive. -/
theorem not_isCompNonexpansive_zero_swapPlaneOp :
    ¬ IsCompNonexpansive (0 : Fin 2) swapPlaneOp := by
  intro h
  have h01 := h (toLp 2 ![0, 1]) 0
  simp only [swapPlaneOp_apply_zero, PiLp.zero_apply, sub_zero, Real.norm_eq_abs] at h01
  norm_num [PiLp.toLp_apply] at h01

/-- The coordinate-swap operator on $\mathbb{R}^2$ is not $1$-nonexpansive. -/
theorem not_isCompNonexpansive_one_swapPlaneOp :
    ¬ IsCompNonexpansive (1 : Fin 2) swapPlaneOp := by
  intro h
  have h10 := h (toLp 2 ![1, 0]) 0
  simp only [swapPlaneOp_apply_one, PiLp.zero_apply, sub_zero, Real.norm_eq_abs] at h10
  norm_num [PiLp.toLp_apply] at h10

/-- The coordinate-swap operator on $\mathbb{R}^2$ is $1$-Lipschitz (NE) but not componentwise
nonexpansive (CW-NE). -/
theorem not_isCWNonexpansive_swapPlaneOp : ¬ IsCWNonexpansive swapPlaneOp :=
  fun h ↦ not_isCompNonexpansive_zero_swapPlaneOp (h 0)

end SwapPlaneExample

/-! ### Componental Firmly Nonexpansive, Relaxed Firmly Nonexpansive, and Averaged Operators -/

section PiLpInnerCoord

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$j$-firmly nonexpansive* ($j$-FNE) if
$\|(T(x))_j - (T(y))_j\|_j^2 \le \langle (T(x))_j - (T(y))_j, x_j - y_j \rangle_j$ for all
$x, y \in \mathcal{H}$. -/
def IsCompFirmlyNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ x y, ‖T x j - T y j‖ ^ 2 ≤ ⟪T x j - T y j, x j - y j⟫_ℝ
theorem isCompFirmlyNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompFirmlyNonexpansive j T =
      ∀ x y, ‖T x j - T y j‖ ^ 2 ≤ ⟪T x j - T y j, x j - y j⟫_ℝ := rfl
@[simp, grind =] theorem isCompFirmlyNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔
      ∀ x y, ‖T x j - T y j‖ ^ 2 ≤ ⟪T x j - T y j, x j - y j⟫_ℝ := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *componentwise firmly nonexpansive* (CW-FNE)
if it is $j$-firmly nonexpansive for every $j \in J$. -/
def IsCWFirmlyNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompFirmlyNonexpansive j T
theorem isCWFirmlyNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWFirmlyNonexpansive T = ∀ j, IsCompFirmlyNonexpansive j T := rfl
@[simp, grind =] theorem isCWFirmlyNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWFirmlyNonexpansive T ↔ ∀ j, IsCompFirmlyNonexpansive j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$(\lambda, j)$-relaxed firmly nonexpansive*
($(\lambda, j)$-RFNE) if $\lambda \in [0, 2]$ and $(T(x))_j = (U_\lambda(x))_j$ for some $j$-FNE
operator $U$. -/
def IsCompRelaxedFirmlyNonexpansiveWith (lam : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  lam ∈ Set.Icc 0 2 ∧
    ∃ U : PiLp 2 H → PiLp 2 H, IsCompFirmlyNonexpansive j U ∧ ∀ x, T x j = relaxOp lam U x j
theorem isCompRelaxedFirmlyNonexpansiveWith_def (lam : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompRelaxedFirmlyNonexpansiveWith lam j T = (lam ∈ Set.Icc 0 2 ∧
      ∃ U : PiLp 2 H → PiLp 2 H,
        IsCompFirmlyNonexpansive j U ∧ ∀ x, T x j = relaxOp lam U x j) := rfl
@[simp, grind =] theorem isCompRelaxedFirmlyNonexpansiveWith_iff {lam : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCompRelaxedFirmlyNonexpansiveWith lam j T ↔ lam ∈ Set.Icc 0 2 ∧
      ∃ U : PiLp 2 H → PiLp 2 H,
        IsCompFirmlyNonexpansive j U ∧ ∀ x, T x j = relaxOp lam U x j := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$j$-relaxed firmly nonexpansive* ($j$-RFNE)
if it is $(\lambda, j)$-RFNE for some $\lambda \in [0, 2]$. -/
def IsCompRelaxedFirmlyNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∃ lam, IsCompRelaxedFirmlyNonexpansiveWith lam j T
theorem isCompRelaxedFirmlyNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompRelaxedFirmlyNonexpansive j T = ∃ lam, IsCompRelaxedFirmlyNonexpansiveWith lam j T := rfl
@[simp, grind =] theorem isCompRelaxedFirmlyNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompRelaxedFirmlyNonexpansive j T ↔ ∃ lam, IsCompRelaxedFirmlyNonexpansiveWith lam j T :=
  Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$\lambda$-componentwise relaxed firmly
nonexpansive* ($\lambda$-CW-RFNE) if it is $(\lambda, j)$-RFNE for every $j \in J$. -/
def IsCWRelaxedFirmlyNonexpansiveWith (lam : ℝ) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompRelaxedFirmlyNonexpansiveWith lam j T
theorem isCWRelaxedFirmlyNonexpansiveWith_def (lam : ℝ) (T : PiLp 2 H → PiLp 2 H) :
    IsCWRelaxedFirmlyNonexpansiveWith lam T = ∀ j, IsCompRelaxedFirmlyNonexpansiveWith lam j T :=
  rfl
@[simp, grind =] theorem isCWRelaxedFirmlyNonexpansiveWith_iff {lam : ℝ}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCWRelaxedFirmlyNonexpansiveWith lam T ↔ ∀ j, IsCompRelaxedFirmlyNonexpansiveWith lam j T :=
  Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *componentwise relaxed firmly nonexpansive*
(CW-RFNE) if it is $j$-RFNE for every $j \in J$. -/
def IsCWRelaxedFirmlyNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompRelaxedFirmlyNonexpansive j T
theorem isCWRelaxedFirmlyNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWRelaxedFirmlyNonexpansive T = ∀ j, IsCompRelaxedFirmlyNonexpansive j T := rfl
@[simp, grind =] theorem isCWRelaxedFirmlyNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWRelaxedFirmlyNonexpansive T ↔ ∀ j, IsCompRelaxedFirmlyNonexpansive j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$(\alpha, j)$-averaged* ($(\alpha, j)$-AV) if
$\alpha \in (0, 1)$ and $(T(x))_j = (1 - \alpha) x_j + \alpha (U(x))_j$ for some $j$-NE $U$. -/
def IsCompAveragedWith (α : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  α ∈ Set.Ioo 0 1 ∧
    ∃ U : PiLp 2 H → PiLp 2 H,
      IsCompNonexpansive j U ∧ ∀ x, T x j = (1 - α) • x j + α • U x j
theorem isCompAveragedWith_def (α : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompAveragedWith α j T = (α ∈ Set.Ioo 0 1 ∧
      ∃ U : PiLp 2 H → PiLp 2 H,
        IsCompNonexpansive j U ∧ ∀ x, T x j = (1 - α) • x j + α • U x j) := rfl
@[simp, grind =] theorem isCompAveragedWith_iff {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompAveragedWith α j T ↔ α ∈ Set.Ioo 0 1 ∧
      ∃ U : PiLp 2 H → PiLp 2 H,
        IsCompNonexpansive j U ∧ ∀ x, T x j = (1 - α) • x j + α • U x j := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$j$-averaged* ($j$-AV) if it is
$(\alpha, j)$-averaged for some $\alpha \in (0, 1)$. -/
def IsCompAveraged (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop := ∃ α, IsCompAveragedWith α j T
theorem isCompAveraged_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompAveraged j T = ∃ α, IsCompAveragedWith α j T := rfl
@[simp, grind =] theorem isCompAveraged_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompAveraged j T ↔ ∃ α, IsCompAveragedWith α j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$\alpha$-componentwise averaged*
($\alpha$-CW-AV) if it is $(\alpha, j)$-averaged for every $j \in J$. -/
def IsCWAveragedWith (α : ℝ) (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompAveragedWith α j T
theorem isCWAveragedWith_def (α : ℝ) (T : PiLp 2 H → PiLp 2 H) :
    IsCWAveragedWith α T = ∀ j, IsCompAveragedWith α j T := rfl
@[simp, grind =] theorem isCWAveragedWith_iff {α : ℝ} {T : PiLp 2 H → PiLp 2 H} :
    IsCWAveragedWith α T ↔ ∀ j, IsCompAveragedWith α j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *componentwise averaged* (CW-AV) if it is
$j$-averaged for every $j \in J$. -/
def IsCWAveraged (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompAveraged j T
theorem isCWAveraged_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWAveraged T = ∀ j, IsCompAveraged j T := rfl
@[simp, grind =] theorem isCWAveraged_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWAveraged T ↔ ∀ j, IsCompAveraged j T := Iff.rfl

/-- Every $j$-firmly nonexpansive operator is $j$-nonexpansive. -/
theorem IsCompFirmlyNonexpansive.isCompNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompFirmlyNonexpansive j T) : IsCompNonexpansive j T := by
  intro x y
  rcases eq_or_ne (T x j) (T y j) with hxy | hxy
  · rw [hxy, sub_self, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖T x j - T y j‖ := norm_sub_pos_iff.mpr hxy
    have hcs : ‖T x j - T y j‖ ^ 2 ≤ ‖T x j - T y j‖ * ‖x j - y j‖ :=
      (hT x y).trans (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_left (by linarith [hcs]) hpos

/-- Every componentwise firmly nonexpansive operator is componentwise nonexpansive. -/
theorem IsCWFirmlyNonexpansive.isCWNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWFirmlyNonexpansive T) : IsCWNonexpansive T :=
  fun j ↦ (hT j).isCompNonexpansive

/-- If $T$ is $j$-firmly nonexpansive, $T^j : H_j \to H_j$ is firmly nonexpansive. -/
theorem IsCompFirmlyNonexpansive.isFirmlyNonexpansive_componentOp {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompFirmlyNonexpansive j T) : IsFirmlyNonexpansive (componentOp T j) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro u v; rw [one_mul, componentOp_apply, componentOp_apply]
  simpa using hT (singleLp j u) (singleLp j v)

/-- A diagonal operator `diagOp U` is $j$-firmly nonexpansive if and only if $U_j$ is firmly
nonexpansive. -/
theorem isCompFirmlyNonexpansive_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompFirmlyNonexpansive j (diagOp U) ↔ IsFirmlyNonexpansive (U j) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  refine ⟨fun h u v ↦ ?_, fun h x y ↦ by simpa using h (x j) (y j)⟩
  rw [one_mul]; simpa using h (singleLp j u) (singleLp j v)

/-- A diagonal operator `diagOp U` is componentwise firmly nonexpansive if and only if every
$U_j : H_j \to H_j$ is firmly nonexpansive. -/
theorem isCWFirmlyNonexpansive_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWFirmlyNonexpansive (diagOp U) ↔ ∀ j, IsFirmlyNonexpansive (U j) :=
  forall_congr' fun _ ↦ isCompFirmlyNonexpansive_diagOp_iff

/-- Any $\beta$-relaxation of a $j$-nonexpansive operator with $\beta \in [0, 1]$ is
$j$-nonexpansive. -/
theorem IsCompNonexpansive.relaxOp_of_mem_Icc {j : J} {U : PiLp 2 H → PiLp 2 H}
    (hU : IsCompNonexpansive j U) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    IsCompNonexpansive j (relaxOp β U) := by
  intro x y
  have hsub : relaxOp β U x j - relaxOp β U y j =
      (1 - β) • (x j - y j) + β • (U x j - U y j) := by
    simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
  calc ‖relaxOp β U x j - relaxOp β U y j‖
      ≤ ‖(1 - β) • (x j - y j)‖ + ‖β • (U x j - U y j)‖ := by rw [hsub]; exact norm_add_le _ _
    _ = (1 - β) * ‖x j - y j‖ + β * ‖U x j - U y j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hβ.2),
          Real.norm_of_nonneg hβ.1]
    _ ≤ (1 - β) * ‖x j - y j‖ + β * ‖x j - y j‖ := by
        linarith [mul_le_mul_of_nonneg_left (hU x y) hβ.1]
    _ = ‖x j - y j‖ := by ring

/-- Any $\beta$-relaxation of a $j$-firmly nonexpansive operator with $\beta \in [0, 1]$ is
$j$-firmly nonexpansive. -/
theorem IsCompFirmlyNonexpansive.relaxOp_of_mem_Icc {j : J} {U : PiLp 2 H → PiLp 2 H}
    (hU : IsCompFirmlyNonexpansive j U) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    IsCompFirmlyNonexpansive j (relaxOp β U) := by
  intro x y
  have hsub : relaxOp β U x j - relaxOp β U y j =
      (1 - β) • (x j - y j) + β • (U x j - U y j) := by
    simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
  rw [hsub, norm_one_sub_smul_add_smul_sq, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h1 := hU x y
  have h2 : 0 ≤ β * (1 - β) * ‖(x j - y j) - (U x j - U y j)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)) (sq_nonneg _)
  have h3 : β * ‖U x j - U y j‖ ^ 2 ≤ β * ⟪U x j - U y j, x j - y j⟫_ℝ :=
    mul_le_mul_of_nonneg_left h1 hβ.1
  linarith

/-- Parameter monotonicity for $(\alpha, j)$-averaged operators on $(0, 1)$. -/
theorem IsCompAveragedWith.mono {α₁ α₂ : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (h12 : α₁ ≤ α₂) (h2 : α₂ < 1) (hT : IsCompAveragedWith α₁ j T) :
    IsCompAveragedWith α₂ j T := by
  obtain ⟨⟨h1_pos, _⟩, U, hU, hTU⟩ := hT
  have h2_pos : 0 < α₂ := h1_pos.trans_le h12
  refine ⟨⟨h2_pos, h2⟩, relaxOp (α₁ / α₂) U,
    hU.relaxOp_of_mem_Icc ⟨div_nonneg h1_pos.le h2_pos.le, div_le_one_of_le₀ h12 h2_pos.le⟩,
    fun x ↦ ?_⟩
  calc T x j = (1 - α₁) • x j + α₁ • U x j := hTU x
    _ = relaxOp α₁ U x j := by
        rw [relaxOp_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    _ = relaxOp α₂ (relaxOp (α₁ / α₂) U) x j := by
        rw [relaxOp_relaxOp, mul_div_cancel₀ _ h2_pos.ne']
    _ = (1 - α₂) • x j + α₂ • relaxOp (α₁ / α₂) U x j := by
        rw [relaxOp_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]

/-- Parameter monotonicity for $(\lambda, j)$-relaxed firmly nonexpansive operators on $[0, 2]$. -/
theorem IsCompRelaxedFirmlyNonexpansiveWith.mono {lam₁ lam₂ : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} (h1 : 0 ≤ lam₁) (h12 : lam₁ ≤ lam₂) (h2 : lam₂ ≤ 2)
    (hT : IsCompRelaxedFirmlyNonexpansiveWith lam₁ j T) :
    IsCompRelaxedFirmlyNonexpansiveWith lam₂ j T := by
  rcases eq_or_lt_of_le (h1.trans h12) with hlam₂_zero | hlam₂_pos
  · have hlam₁_zero : lam₁ = 0 := le_antisymm (h12.trans hlam₂_zero.symm.le) h1
    rwa [← hlam₂_zero, ← hlam₁_zero]
  · obtain ⟨_, U, hU, hTU⟩ := hT
    refine ⟨⟨hlam₂_pos.le, h2⟩, relaxOp (lam₁ / lam₂) U,
      hU.relaxOp_of_mem_Icc ⟨div_nonneg h1 hlam₂_pos.le, div_le_one_of_le₀ h12 hlam₂_pos.le⟩,
      fun x ↦ ?_⟩
    rw [relaxOp_relaxOp, mul_div_cancel₀ _ hlam₂_pos.ne', hTU x]

/-! ### Five-Way Characterization of $j$-Firmly Nonexpansive Operators -/

/-- $T$ is $j$-firmly nonexpansive if and only if $T_2 = 2T - \mathrm{Id}$ is $j$-nonexpansive. -/
theorem isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two {j : J}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔ IsCompNonexpansive j (relaxOp 2 T) := by
  simp only [isCompFirmlyNonexpansive_iff, isCompNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : relaxOp 2 T x j - relaxOp 2 T y j =
      (2 : ℝ) • (T x j - T y j) - (x j - y j) := by
    simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
  have hexp : ‖(2 : ℝ) • (T x j - T y j) - (x j - y j)‖ ^ 2 =
      4 * ‖T x j - T y j‖ ^ 2 - 4 * ⟪T x j - T y j, x j - y j⟫_ℝ + ‖x j - y j‖ ^ 2 := by
    rw [norm_sub_sq_real ((2 : ℝ) • (T x j - T y j)) (x j - y j), norm_smul, Real.norm_ofNat,
      real_inner_smul_left]; ring
  have hsq_iff : ‖(2 : ℝ) • (T x j - T y j) - (x j - y j)‖ ≤ ‖x j - y j‖ ↔
      ‖(2 : ℝ) • (T x j - T y j) - (x j - y j)‖ ^ 2 ≤ ‖x j - y j‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs⟩
  rw [hsub, hsq_iff, hexp]
  constructor <;> intro h <;> linarith

/-- $T$ is $j$-firmly nonexpansive if and only if $T_\lambda$ is $j$-nonexpansive for all
$\lambda \in [0, 2]$. -/
theorem isCompFirmlyNonexpansive_iff_forall_relaxOp {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, IsCompNonexpansive j (relaxOp lam T) := by
  rw [isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two]
  refine ⟨fun h2 lam hlam ↦ ?_, fun h ↦ h 2 ⟨by norm_num, le_rfl⟩⟩
  have heq : relaxOp lam T = relaxOp (lam / 2) (relaxOp 2 T) := by
    rw [relaxOp_relaxOp, div_mul_cancel₀ _ two_ne_zero]
  rw [heq]; exact h2.relaxOp_of_mem_Icc ⟨by linarith [hlam.1], by linarith [hlam.2]⟩

/-- $T$ is $j$-firmly nonexpansive if and only if $T(x) = \frac{1}{2} (x + S(x))$ for all $x$ for
some $j$-nonexpansive operator $S$. -/
theorem isCompFirmlyNonexpansive_iff_exists_half_add {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔
      ∃ S : PiLp 2 H → PiLp 2 H, IsCompNonexpansive j S ∧ ∀ x, T x = (1 / 2 : ℝ) • (x + S x) := by
  rw [isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two]
  constructor
  · intro h2
    refine ⟨relaxOp 2 T, h2, fun x ↦ ?_⟩
    ext k; simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
  · rintro ⟨S, hS, hTS⟩
    have heq : relaxOp 2 T = S := by
      ext x k
      have hx := congrArg (fun z ↦ z k) (hTS x)
      simp only [PiLp.smul_apply, PiLp.add_apply] at hx
      simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hx]; module
    rwa [heq]

/-- $T$ is $j$-firmly nonexpansive if and only if $T$ is $(\frac{1}{2}, j)$-averaged. -/
theorem isCompFirmlyNonexpansive_iff_isCompAveragedWith_one_half {j : J}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔ IsCompAveragedWith (1 / 2) j T := by
  rw [isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two, isCompAveragedWith_iff]
  constructor
  · intro h2
    refine ⟨by norm_num, relaxOp 2 T, h2, fun x ↦ ?_⟩
    simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
  · rintro ⟨-, U, hU, hTU⟩ x y
    have hEq : ∀ z, relaxOp 2 T z j = U z j := fun z ↦ by
      simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hTU z]; module
    rw [hEq x, hEq y]; exact hU x y

/-- Squared-norm residual characterization of $j$-firm nonexpansiveness. -/
theorem isCompFirmlyNonexpansive_iff_norm_sq_le_sub {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j T ↔
      ∀ x y : PiLp 2 H,
        ‖T x j - T y j‖ ^ 2 ≤
          ‖x j - y j‖ ^ 2 - ‖(x j - T x j) - (y j - T y j)‖ ^ 2 := by
  simp only [isCompFirmlyNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (x j - T x j) - (y j - T y j) = (x j - y j) - (T x j - T y j) := by abel
  have hexp : ‖(x j - y j) - (T x j - T y j)‖ ^ 2 =
      ‖x j - y j‖ ^ 2 - 2 * ⟪T x j - T y j, x j - y j⟫_ℝ + ‖T x j - T y j‖ ^ 2 := by
    rw [norm_sub_sq_real (x j - y j) (T x j - T y j), real_inner_comm]
  rw [hsub, hexp]; constructor <;> intro h <;> linarith

/-- $\mathrm{Id} - T$ is $j$-firmly nonexpansive if and only if $T$ is $j$-firmly nonexpansive. -/
theorem isCompFirmlyNonexpansive_sub_id_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompFirmlyNonexpansive j (fun x ↦ x - T x) ↔ IsCompFirmlyNonexpansive j T := by
  rw [isCompFirmlyNonexpansive_iff_norm_sq_le_sub, isCompFirmlyNonexpansive_iff_norm_sq_le_sub]
  refine forall₂_congr fun x y ↦ ?_
  simp only [PiLp.sub_apply, sub_sub_cancel]; constructor <;> intro h <;> linarith

/-- **Five-way characterization of $j$-firmly nonexpansive operators**: equivalence of $j$-FNE of
$T$, $j$-NE of $T_\lambda$ on $[0, 2]$, $T = \frac{1}{2}(\mathrm{Id} + S)$ for $j$-NE $S$, $j$-FNE
of $\mathrm{Id} - T$, and the squared-norm residual bound. -/
theorem isCompFirmlyNonexpansive_tfae (j : J) (T : PiLp 2 H → PiLp 2 H) :
    List.TFAE [
      IsCompFirmlyNonexpansive j T,
      ∀ lam ∈ Set.Icc (0 : ℝ) 2, IsCompNonexpansive j (relaxOp lam T),
      ∃ S : PiLp 2 H → PiLp 2 H, IsCompNonexpansive j S ∧ ∀ x, T x = (1 / 2 : ℝ) • (x + S x),
      IsCompFirmlyNonexpansive j (fun x ↦ x - T x),
      ∀ x y : PiLp 2 H,
        ‖T x j - T y j‖ ^ 2 ≤
          ‖x j - y j‖ ^ 2 - ‖(x j - T x j) - (y j - T y j)‖ ^ 2] := by
  refine List.tfae_of_forall (b := IsCompFirmlyNonexpansive j T) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isCompFirmlyNonexpansive_iff_forall_relaxOp.symm
  · exact isCompFirmlyNonexpansive_iff_exists_half_add.symm
  · exact isCompFirmlyNonexpansive_sub_id_iff
  · exact isCompFirmlyNonexpansive_iff_norm_sq_le_sub.symm

/-! ### Convex Combinations and Weighted Simultaneous Relaxations -/

/-- Any convex combination $\sum_{i \in I} w_i T_i$ of $j$-firmly nonexpansive operators with
$w \in \Delta_I$ is $j$-firmly nonexpansive. -/
theorem isCompFirmlyNonexpansive_sum {I : Type*} [Fintype I] {j : J} {w : I → ℝ}
    (hw : w ∈ simplexWeights I) {T : I → PiLp 2 H → PiLp 2 H}
    (hT : ∀ i, IsCompFirmlyNonexpansive j (T i)) :
    IsCompFirmlyNonexpansive j (fun x ↦ ∑ i, w i • T i x) := by
  rw [isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two]
  intro x y
  have hS : ∀ z : PiLp 2 H,
      relaxOp 2 (fun u ↦ ∑ i, w i • T i u) z j = ∑ i, w i • relaxOp 2 (T i) z j := fun z ↦ by
    have hz : z j = ∑ i, w i • z j := by rw [← Finset.sum_smul, hw.2, one_smul]
    simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, ofLp_sum,
      Finset.sum_apply]
    conv_lhs => rw [hz]
    simp only [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by module
  rw [hS x, hS y, ← Finset.sum_sub_distrib]
  have h2 : ∀ i, IsCompNonexpansive j (relaxOp 2 (T i)) :=
    fun i ↦ isCompFirmlyNonexpansive_iff_isCompNonexpansive_relaxOp_two.mp (hT i)
  calc ‖∑ i, (w i • relaxOp 2 (T i) x j - w i • relaxOp 2 (T i) y j)‖
      ≤ ∑ i, ‖w i • (relaxOp 2 (T i) x j - relaxOp 2 (T i) y j)‖ := by
        simp_rw [← smul_sub]; exact norm_sum_le _ _
    _ = ∑ i, w i * ‖relaxOp 2 (T i) x j - relaxOp 2 (T i) y j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_smul, Real.norm_of_nonneg (hw.1 i)]
    _ ≤ ∑ i, w i * ‖x j - y j‖ :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h2 i x y) (hw.1 i)
    _ = ‖x j - y j‖ := by rw [← Finset.sum_mul, hw.2, one_mul]

/-- Any convex combination $\sum_{i \in I} w_i T_i$ of componentwise firmly nonexpansive operators
with $w \in \Delta_I$ is componentwise firmly nonexpansive. -/
theorem isCWFirmlyNonexpansive_sum {I : Type*} [Fintype I] {w : I → ℝ}
    (hw : w ∈ simplexWeights I) {T : I → PiLp 2 H → PiLp 2 H}
    (hT : ∀ i, IsCWFirmlyNonexpansive (T i)) :
    IsCWFirmlyNonexpansive (fun x ↦ ∑ i, w i • T i x) :=
  fun j ↦ isCompFirmlyNonexpansive_sum hw fun i ↦ hT i j

/-- Weighted simultaneous relaxation at coordinate $j$: if $w_i \ge 0$, $W = \sum_i w_i > 0$, each
$T_i$ is $j$-FNE, $\lambda \in [0, 2 / W]$, and
$(S(x))_j = x_j + \lambda \sum_i w_i (T_i^j(x_j) - x_j)$, then $S$ is $(\lambda W, j)$-RFNE. -/
theorem isCompRelaxedFirmlyNonexpansiveWith_weighted {I : Type*} [Fintype I] {j : J}
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompFirmlyNonexpansive j (T i))
    {lam : ℝ} (hlam : lam ∈ Set.Icc 0 (2 / ∑ i, w i))
    {S : PiLp 2 H → PiLp 2 H}
    (hS : ∀ x, S x j = x j + lam • ∑ i, w i • (componentOp (T i) j (x j) - x j)) :
    IsCompRelaxedFirmlyNonexpansiveWith (lam * ∑ i, w i) j S := by
  set W : ℝ := ∑ i, w i
  have hlamW : lam * W ∈ Set.Icc 0 2 := ⟨mul_nonneg hlam.1 hw_pos.le,
    (mul_le_mul_of_nonneg_right hlam.2 hw_pos.le).trans_eq (div_mul_cancel₀ 2 hw_pos.ne')⟩
  let v : I → ℝ := fun i ↦ w i / W
  have hv : v ∈ simplexWeights I := ⟨fun i ↦ div_nonneg (hw i) hw_pos.le, by
    simp only [v, ← Finset.sum_div]; exact div_self hw_pos.ne'⟩
  refine ⟨hlamW, fun x ↦ ∑ i, v i • T i x, isCompFirmlyNonexpansive_sum hv hT, fun x ↦ ?_⟩
  rw [hS x]
  have hx : x j = ∑ i, v i • x j := by rw [← Finset.sum_smul, hv.2, one_smul]
  have hdiff : (∑ i : I, v i • T i x) j - x j = ∑ i, v i • (T i x j - x j) := by
    rw [ofLp_sum, Finset.sum_apply]
    conv_lhs => rhs; rw [hx]
    simp only [PiLp.smul_apply, ← Finset.sum_sub_distrib, smul_sub]
  simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hdiff, mul_smul]
  rw [Finset.smul_sum (r := W)]
  have hsum : ∑ i, w i • (componentOp (T i) j (x j) - x j) =
      ∑ i, W • v i • (T i x j - x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hT i).isCompNonexpansive.componentOp_apply_coord x, smul_smul,
      mul_div_cancel₀ _ hw_pos.ne']
  rw [hsum]

/-- Coordinate specialization of weighted simultaneous relaxation to `nonlinDropOp`. -/
theorem isCompRelaxedFirmlyNonexpansiveWith_nonlinDropOp {I : Type*} [Fintype I] {j : J}
    {w : I → J → ℝ} (hw : ∀ i, 0 ≤ w i j) (hw_pos : 0 < ∑ i, w i j)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompFirmlyNonexpansive j (T i))
    {lam : J → ℝ} (hlam : lam j ∈ Set.Icc 0 (2 / ∑ i, w i j)) :
    IsCompRelaxedFirmlyNonexpansiveWith (lam j * ∑ i, w i j) j (nonlinDropOp w lam T) := by
  refine isCompRelaxedFirmlyNonexpansiveWith_weighted hw hw_pos hT hlam fun x ↦ ?_
  rw [nonlinDropOp_apply]
  have hsum : ∑ i, w i j • (T i x j - x j) =
      ∑ i, w i j • (componentOp (T i) j (x j) - x j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hT i).isCompNonexpansive.componentOp_apply_coord x]
  rw [hsum]

end PiLpInnerCoord

section PiLpFiniteInner

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- $T$ is componentwise averaged if and only if $T = U_\alpha$ for a common $\alpha \in (0, 1)$ and
a componentwise nonexpansive operator $U$. -/
theorem isCWAveraged_iff_exists_isCWNonexpansive {T : PiLp 2 H → PiLp 2 H} :
    IsCWAveraged T ↔
      ∃ α ∈ Set.Ioo (0 : ℝ) 1, ∃ U : PiLp 2 H → PiLp 2 H,
        IsCWNonexpansive U ∧ T = relaxOp α U := by
  let _ : Fintype J := Fintype.ofFinite J
  constructor
  · intro hT
    rcases isEmpty_or_nonempty J with hEmpty | hNonempty
    · refine ⟨1 / 2, by norm_num, id, fun j ↦ isEmptyElim j, ?_⟩; ext x j; exact isEmptyElim j
    · have : Nonempty J := hNonempty
      choose αf hαf using hT
      obtain ⟨j₀⟩ := hNonempty
      let α : ℝ := Finset.univ.sup' Finset.univ_nonempty αf
      have hα_pos : 0 < α :=
        (hαf j₀).1.1.trans_le (Finset.le_sup' (f := αf) (Finset.mem_univ j₀))
      have hα_lt : α < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ (hαf j).1.2
      have hTα : ∀ j, IsCompAveragedWith α j T := fun j ↦
        (hαf j).mono (Finset.le_sup' (f := αf) (Finset.mem_univ j)) hα_lt
      choose W hW_ne hTW using fun j ↦ (hTα j).2
      let U : PiLp 2 H → PiLp 2 H := diagOp fun j ↦ componentOp (W j) j
      have hU : IsCWNonexpansive U :=
        isCWNonexpansive_diagOp_iff.mpr fun j ↦ (hW_ne j).lipschitzWith_one_componentOp
      refine ⟨α, ⟨hα_pos, hα_lt⟩, U, hU, ?_⟩
      ext x j
      rw [hTW j x, relaxOp_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      simp [U, (hW_ne j).componentOp_apply_coord x]
  · rintro ⟨α, hα, U, hU, rfl⟩ j
    refine ⟨α, hα, U, hU j, fun x ↦ ?_⟩
    rw [relaxOp_eq_smul_add, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]

/-- $T$ is componentwise relaxed firmly nonexpansive if and only if $T = U_\lambda$ for a common
$\lambda \in [0, 2]$ and a componentwise firmly nonexpansive operator $U$. -/
theorem isCWRelaxedFirmlyNonexpansive_iff_exists_isCWFirmlyNonexpansive
    {T : PiLp 2 H → PiLp 2 H} :
    IsCWRelaxedFirmlyNonexpansive T ↔
      ∃ lam ∈ Set.Icc (0 : ℝ) 2, ∃ U : PiLp 2 H → PiLp 2 H,
        IsCWFirmlyNonexpansive U ∧ T = relaxOp lam U := by
  let _ : Fintype J := Fintype.ofFinite J
  constructor
  · intro hT
    rcases isEmpty_or_nonempty J with hEmpty | hNonempty
    · refine ⟨1, by norm_num, id, fun j ↦ isEmptyElim j, ?_⟩; ext x j; exact isEmptyElim j
    · have : Nonempty J := hNonempty
      choose lamf hlamf using hT
      obtain ⟨j₀⟩ := hNonempty
      let lam : ℝ := Finset.univ.sup' Finset.univ_nonempty lamf
      have hlam0 : 0 ≤ lam :=
        (hlamf j₀).1.1.trans (Finset.le_sup' (f := lamf) (Finset.mem_univ j₀))
      have hlam2 : lam ≤ 2 :=
        (Finset.sup'_le_iff Finset.univ_nonempty lamf).mpr fun j _ ↦ (hlamf j).1.2
      have hTlam : ∀ j, IsCompRelaxedFirmlyNonexpansiveWith lam j T := fun j ↦
        (hlamf j).mono (hlamf j).1.1 (Finset.le_sup' (f := lamf) (Finset.mem_univ j)) hlam2
      choose W hW_fne hTW using fun j ↦ (hTlam j).2
      let U : PiLp 2 H → PiLp 2 H := diagOp fun j ↦ componentOp (W j) j
      have hU : IsCWFirmlyNonexpansive U :=
        isCWFirmlyNonexpansive_diagOp_iff.mpr fun j ↦ (hW_fne j).isFirmlyNonexpansive_componentOp
      refine ⟨lam, ⟨hlam0, hlam2⟩, U, hU, ?_⟩
      ext x j; rw [hTW j x]
      simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
      simp [U, (hW_fne j).isCompNonexpansive.componentOp_apply_coord x]
  · rintro ⟨lam, hlam, U, hU, rfl⟩ j
    exact ⟨lam, hlam, U, hU j, fun _ ↦ rfl⟩

end PiLpFiniteInner

section PiLpFintypeInner

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- Every componentwise firmly nonexpansive operator on `PiLp 2 H` is globally firmly
nonexpansive. -/
theorem IsCWFirmlyNonexpansive.isFirmlyNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWFirmlyNonexpansive T) : IsFirmlyNonexpansive T := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y; rw [one_mul, PiLp.norm_sq_eq_of_L2 H, PiLp.inner_apply]
  exact Finset.sum_le_sum fun j _ ↦ hT j x y

/-- Every componentwise averaged operator on `PiLp 2 H` is globally averaged. -/
theorem IsCWAveraged.isAveragedOp {T : PiLp 2 H → PiLp 2 H} (hT : IsCWAveraged T) :
    IsAveragedOp T := by
  obtain ⟨α, hα, U, hU, rfl⟩ := isCWAveraged_iff_exists_isCWNonexpansive.mp hT
  exact ⟨α, hα, U, hU.lipschitzWith_one, fun x ↦ relaxOp_eq_smul_add α U x⟩

/-- Every componentwise relaxed firmly nonexpansive operator on `PiLp 2 H` is globally relaxed
firmly nonexpansive. -/
theorem IsCWRelaxedFirmlyNonexpansive.isRelaxedFirmlyNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWRelaxedFirmlyNonexpansive T) : IsRelaxedFirmlyNonexpansive T := by
  obtain ⟨lam, hlam, U, hU, rfl⟩ :=
    isCWRelaxedFirmlyNonexpansive_iff_exists_isCWFirmlyNonexpansive.mp hT
  exact ⟨lam, hlam, U, hU.isFirmlyNonexpansive, rfl⟩

/-- Componentwise relaxed firm nonexpansiveness of `nonlinDropOp` under uniform scalar step size
$\lambda \in [0, 2 / \max_j w_{\cdot j}]$. -/
theorem isCWRelaxedFirmlyNonexpansiveWith_nonlinDropOp [Nonempty J] {I : Type*} [Fintype I]
    {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw_pos : ∀ j, 0 < ∑ i, w i j)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWFirmlyNonexpansive (T i))
    {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 (2 / Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j))) :
    IsCWRelaxedFirmlyNonexpansiveWith
      (lam * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j))
      (nonlinDropOp w (fun _ ↦ lam) T) := by
  set wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j)
  intro j
  set wj : ℝ := ∑ i, w i j
  have hwj_le : wj ≤ wMax := Finset.le_sup' (f := fun k ↦ ∑ i, w i k) (Finset.mem_univ j)
  have hwMax_pos : 0 < wMax := (hw_pos j).trans_le hwj_le
  have hlam_j : lam ∈ Set.Icc 0 (2 / wj) :=
    ⟨hlam.1, hlam.2.trans (div_le_div_of_nonneg_left (by norm_num) (hw_pos j) hwj_le)⟩
  have hcomp := isCompRelaxedFirmlyNonexpansiveWith_nonlinDropOp (fun i ↦ hw i j) (hw_pos j)
    (fun i ↦ hT i j) (lam := fun _ ↦ lam) hlam_j
  have hprod_le : lam * wMax ≤ 2 :=
    (mul_le_mul_of_nonneg_right hlam.2 hwMax_pos.le).trans_eq (div_mul_cancel₀ 2 hwMax_pos.ne')
  exact hcomp.mono (mul_nonneg hlam.1 (hw_pos j).le)
    (mul_le_mul_of_nonneg_left hwj_le hlam.1) hprod_le

/-- Global $(\lambda w_{\max})$-relaxed firm nonexpansiveness of `nonlinDropOp` under the
hypotheses of `isCWRelaxedFirmlyNonexpansiveWith_nonlinDropOp`. -/
theorem isRelaxedFirmlyNonexpansiveWith_nonlinDropOp [Nonempty J] {I : Type*} [Fintype I]
    {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw_pos : ∀ j, 0 < ∑ i, w i j)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWFirmlyNonexpansive (T i))
    {lam : ℝ}
    (hlam : lam ∈ Set.Icc 0 (2 / Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j))) :
    IsRelaxedFirmlyNonexpansiveWith
      (lam * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j))
      (nonlinDropOp w (fun _ ↦ lam) T) := by
  have hcw := isCWRelaxedFirmlyNonexpansiveWith_nonlinDropOp hw hw_pos hT hlam
  set μ : ℝ := lam * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i, w i j)
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hμ : μ ∈ Set.Icc 0 2 := (hcw j₀).1
  choose W hW_fne hTW using fun j ↦ (hcw j).2
  let U : PiLp 2 H → PiLp 2 H := diagOp fun j ↦ componentOp (W j) j
  have hU : IsCWFirmlyNonexpansive U :=
    isCWFirmlyNonexpansive_diagOp_iff.mpr fun j ↦ (hW_fne j).isFirmlyNonexpansive_componentOp
  refine ⟨hμ, U, hU.isFirmlyNonexpansive, ?_⟩
  ext x j; rw [hTW j x]
  simp only [relaxOp_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  simp [U, (hW_fne j).isCompNonexpansive.componentOp_apply_coord x]

end PiLpFintypeInner

end Papers.arxiv_2111_02830
