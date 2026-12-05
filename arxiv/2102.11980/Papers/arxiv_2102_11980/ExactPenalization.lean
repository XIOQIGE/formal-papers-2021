module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaizhao Sun, Mou Sun, and Wotao Yin,
   "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs",
   arXiv:2102.11980 (2021-02-23), https://arxiv.org/abs/2102.11980. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2102_11980.Defs

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Exact Penalization and Sharp Duality Criteria for Two-Block MILPs

Monotonicity, strong augmented Lagrangian duality, exact penalization thresholds, and perturbation
characterizations for two-block mixed-integer linear programs formalized from Kaizhao Sun, Mou Sun,
and Wotao Yin, "Decomposition Methods for Global Solutions of Mixed-Integer Linear Programs"
(`arXiv:2102.11980`, 2021-02-23).

## Main declarations

- **Monotonicity and exact-penalization / dual-optimality bridges**:
  `TwoBlockMILP.pairSupportsExactPenalization_of_le`,
  `TwoBlockMILP.alDualFun_eq_optVal_of_pairSupportsExactPenalization`,
  `TwoBlockMILP.mem_dualOptSet_of_pairSupportsExactPenalization`,
  `TwoBlockMILP.pairSupportsExactPenalization_of_alDualFun_eq_optVal_lt`.
- **Exact penalization threshold and strong AL duality**:
  `TwoBlockMILP.exists_exactPenalization_threshold`,
  `TwoBlockMILP.supportsExactPenalization_of_assumption21`,
  `TwoBlockMILP.alDualOptVal_eq_optVal`,
  `TwoBlockMILP.mem_dualOptSet_iff_eq_optVal`,
  `TwoBlockMILP.nonempty_dualOptSet`.
- **Sharp criterion for exact penalization**:
  `TwoBlockMILP.pairSupportsExactPenalization_imp_dualOpt`,
  `TwoBlockMILP.alDualFun_eq_optVal_iff_forall_pPerturbEReal`,
  `TwoBlockMILP.dualOptSet_iff_forall_pPerturbEReal`,
  `TwoBlockMILP.exists_pos_ball_pPerturbEReal_of_mem_dualOptSet`.

## Source correspondence

- `S2_Literature.tex`, `\label{Subsection: exact penalty}`:
  - `\label{def: exact penalization}` and monotonicity bridges:
    `TwoBlockMILP.pairSupportsExactPenalization_of_le`,
    `TwoBlockMILP.alDualFun_eq_optVal_of_pairSupportsExactPenalization`,
    `TwoBlockMILP.mem_dualOptSet_of_pairSupportsExactPenalization`,
    `TwoBlockMILP.pairSupportsExactPenalization_of_alDualFun_eq_optVal_lt`.
  - `\label{thm: mip exact penaliztion}` (Feizollahi–Ahmed–Sun):
    `TwoBlockMILP.exists_exactPenalization_threshold`,
    `TwoBlockMILP.supportsExactPenalization_of_assumption21`,
    `TwoBlockMILP.alDualOptVal_eq_optVal`,
    `TwoBlockMILP.mem_dualOptSet_iff_eq_optVal`,
    `TwoBlockMILP.nonempty_dualOptSet`.
  - `\label{thm: exact}`:
    `TwoBlockMILP.pairSupportsExactPenalization_imp_dualOpt`,
    `TwoBlockMILP.alDualFun_eq_optVal_iff_forall_pPerturbEReal`,
    `TwoBlockMILP.dualOptSet_iff_forall_pPerturbEReal`,
    `TwoBlockMILP.exists_pos_ball_pPerturbEReal_of_mem_dualOptSet`.

## Formalization notes

In `S2_Literature.tex` (`arXiv:2102.11980`, 2021-02-23, `\label{thm: exact}`), the source states
a three-way equivalence under standing assumption `\label{assumption: mip}` between: (i) exact
penalization for `(\lambda, \rho)`, (ii) dual optimality of `(\lambda, \rho)` with `\rho \ge 0`,
and (iii) the local perturbation inequality
`p(u) \ge p(0) + \langle \lambda, u \rangle - \rho \|u\|_1` on `\overline{B}_1(0; r)` for some
`r > 0`. The true implications formalized here are `(i) -> (ii)`, `(ii) <-> global (iii)` on all
of `\mathbb{R}^m`, `(ii) -> local (iii)`, and `(ii)` at `(\lambda, \rho)` implying `(i)` at
`(\lambda, \rho')` for every `\rho' > \rho`. Both `(ii) -> (i)` at the boundary penalty `\rho`
and `local (iii) -> (ii)` are false in general under `\label{assumption: mip}` and are
counterexampled separately in `ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2102_11980

open Optimization
open scoped Matrix

namespace TwoBlockMILP

section ContinuityHelpers

private lemma continuous_mulVec_local {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    Continuous fun x : n → ℝ ↦ A *ᵥ x :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_const : Continuous fun _ : n → ℝ ↦ A i j).mul (continuous_apply j)

private lemma continuous_dotProduct_const_local {n : Type*} [Fintype n] (c : n → ℝ) :
    Continuous fun x : n → ℝ ↦ c ⬝ᵥ x :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)

private lemma continuous_residual_prod {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.residual p.1 p.2 := by
  simp_rw [P.residual_def]
  exact ((continuous_mulVec_local P.aReal).comp continuous_fst).add
    ((continuous_mulVec_local P.bReal).comp continuous_snd)

private lemma continuous_obj_prod {m n d : ℕ} (P : TwoBlockMILP m n d) :
    Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ P.obj p.1 p.2 := by
  simp_rw [P.obj_def]
  exact ((continuous_dotProduct_const_local P.cReal).comp continuous_fst).add
    ((continuous_dotProduct_const_local P.gReal).comp continuous_snd)

end ContinuityHelpers

section Bridges

variable {m n d : ℕ} (P : TwoBlockMILP m n d)

private lemma alFun_eq_obj_of_residual_zero {x : Fin n → ℝ} {z : Fin d → ℝ}
    (hres : P.residual x z = 0) (lam : Fin m → ℝ) (rho : ℝ) :
    P.alFun x z lam rho = P.obj x z := by
  rw [P.alFun_def, hres, dotProduct_zero, l1Norm_zero, mul_zero, add_zero, add_zero]

private lemma alFun_mono_rho_pointwise (x : Fin n → ℝ) (z : Fin d → ℝ) (lam : Fin m → ℝ)
    {rho₁ rho₂ : ℝ} (hle : rho₁ ≤ rho₂) :
    P.alFun x z lam rho₁ ≤ P.alFun x z lam rho₂ := by
  rw [P.alFun_def, P.alFun_def]
  gcongr
  exact l1Norm_nonneg _

private lemma residual_eq_zero_of_alFun_le {x : Fin n → ℝ} {z : Fin d → ℝ}
    {lam : Fin m → ℝ} {rho₁ rho₂ : ℝ} (hlt : rho₁ < rho₂)
    (hle : P.alFun x z lam rho₂ ≤ P.alFun x z lam rho₁) :
    P.residual x z = 0 := by
  rw [P.alFun_def, P.alFun_def] at hle
  by_contra hne
  have hl1 : 0 < l1Norm (P.residual x z) :=
    lt_of_le_of_ne (l1Norm_nonneg _) (fun heq ↦ hne (l1Norm_eq_zero.mp heq.symm))
  linarith [mul_pos (sub_pos.mpr hlt) hl1]

/-- Monotonicity of exact penalization in the penalty parameter `rho`: if `P.IsAssumption21` holds
and `(lam, rho₁)` supports exact penalization, then `(lam, rho₂)` supports exact penalization for
every `rho₂ ≥ rho₁`. -/
theorem pairSupportsExactPenalization_of_le (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho₁ rho₂ : ℝ}
    (h : P.PairSupportsExactPenalization lam rho₁) (hle : rho₁ ≤ rho₂) :
    P.PairSupportsExactPenalization lam rho₂ := by
  rw [pairSupportsExactPenalization_iff] at h ⊢
  rcases hle.eq_or_lt with rfl | hlt
  · exact h
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hStarPrimal : (xStar, zStar) ∈ P.primalArgmin := mem_primalArgmin_iff.mpr hopt
  have hStarAL₁ : (xStar, zStar) ∈ P.alArgmin lam rho₁ := h ▸ hStarPrimal
  ext ⟨x, z⟩
  simp only [mem_primalArgmin_iff, mem_alArgmin_iff]
  constructor
  · intro hxz
    have hxzAL₁ : (x, z) ∈ P.alArgmin lam rho₁ := h ▸ mem_primalArgmin_iff.mpr hxz
    refine ⟨hxz.mem_X, hxz.mem_Z, fun x' hx' z' hz' ↦ ?_⟩
    calc P.alFun x z lam rho₂
        = P.alFun x z lam rho₁ := by
          rw [P.alFun_eq_obj_of_residual_zero hxz.residual_eq,
            P.alFun_eq_obj_of_residual_zero hxz.residual_eq]
      _ ≤ P.alFun x' z' lam rho₁ := (mem_alArgmin_iff.mp hxzAL₁).2.2 x' hx' z' hz'
      _ ≤ P.alFun x' z' lam rho₂ := P.alFun_mono_rho_pointwise x' z' lam hlt.le
  · rintro ⟨hx, hz, hmin⟩
    have hle_Star : P.alFun x z lam rho₂ ≤ P.alFun xStar zStar lam rho₂ :=
      hmin xStar hopt.mem_X zStar hopt.mem_Z
    have hStar_eq : P.alFun xStar zStar lam rho₂ = P.alFun xStar zStar lam rho₁ := by
      rw [P.alFun_eq_obj_of_residual_zero hopt.residual_eq,
        P.alFun_eq_obj_of_residual_zero hopt.residual_eq]
    have hStar_le : P.alFun xStar zStar lam rho₁ ≤ P.alFun x z lam rho₁ :=
      (mem_alArgmin_iff.mp hStarAL₁).2.2 x hx z hz
    have hres0 : P.residual x z = 0 :=
      P.residual_eq_zero_of_alFun_le hlt (hle_Star.trans (hStar_eq ▸ hStar_le))
    refine ⟨⟨hx, hz, hres0⟩, fun x' z' hf' ↦ ?_⟩
    have hmin' := hmin x' hf'.1 z' hf'.2.1
    rwa [P.alFun_eq_obj_of_residual_zero hres0, P.alFun_eq_obj_of_residual_zero hf'.2.2] at hmin'

/-- Exact penalization implies zero duality gap: under `P.IsAssumption21`, if `(lam, rho)` supports
exact penalization then `P.alDualFun lam rho = P.optVal`. -/
theorem alDualFun_eq_optVal_of_pairSupportsExactPenalization (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} (h : P.PairSupportsExactPenalization lam rho) :
    P.alDualFun lam rho = P.optVal := by
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hStarAL : (xStar, zStar) ∈ P.alArgmin lam rho := by
    rw [← pairSupportsExactPenalization_iff.mp h]
    exact mem_primalArgmin_iff.mpr hopt
  have hObjEq : P.obj xStar zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  have hDualEq : P.alFun xStar zStar lam rho = P.alDualFun lam rho :=
    le_antisymm
      (P.le_alDualFun_of_forall (P.nonempty_X hA) (P.nonempty_Z hA) fun x' hx' z' hz' ↦
        (mem_alArgmin_iff.mp hStarAL).2.2 x' hx' z' hz')
      (P.alDualFun_le_alFun hA.compact_X hA.compact_Z hopt.mem_X hopt.mem_Z lam rho)
  rw [← hDualEq, P.alFun_eq_obj_of_residual_zero hopt.residual_eq, hObjEq]

/-- Under `P.IsAssumption21`, any pair `(lam, rho)` with `0 ≤ rho` supporting exact penalization is
an augmented Lagrangian dual maximizer in `P.dualOptSet`. -/
theorem mem_dualOptSet_of_pairSupportsExactPenalization (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} (hrho : 0 ≤ rho)
    (h : P.PairSupportsExactPenalization lam rho) :
    (lam, rho) ∈ P.dualOptSet := by
  rw [mem_dualOptSet_iff]
  refine ⟨hrho, fun lam' rho' _ ↦ ?_⟩
  rw [P.alDualFun_eq_optVal_of_pairSupportsExactPenalization hA h]
  exact P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam' rho'

/-- Any zero-gap dual point `(lam, rho₁)` supports exact penalization at every strictly larger
penalty parameter `rho₂ > rho₁`. -/
theorem pairSupportsExactPenalization_of_alDualFun_eq_optVal_lt (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho₁ rho₂ : ℝ}
    (heq : P.alDualFun lam rho₁ = P.optVal) (hlt : rho₁ < rho₂) :
    P.PairSupportsExactPenalization lam rho₂ := by
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hStarObj : P.obj xStar zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  rw [pairSupportsExactPenalization_iff]
  ext ⟨x, z⟩
  simp only [mem_primalArgmin_iff, mem_alArgmin_iff]
  constructor
  · intro hxz
    have hxzObj : P.obj x z = P.optVal :=
      ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hxz).2
    refine ⟨hxz.mem_X, hxz.mem_Z, fun x' hx' z' hz' ↦ ?_⟩
    calc P.alFun x z lam rho₂
        = P.optVal := by rw [P.alFun_eq_obj_of_residual_zero hxz.residual_eq, hxzObj]
      _ = P.alDualFun lam rho₁ := heq.symm
      _ ≤ P.alFun x' z' lam rho₁ := P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx' hz' lam rho₁
      _ ≤ P.alFun x' z' lam rho₂ := P.alFun_mono_rho_pointwise x' z' lam hlt.le
  · rintro ⟨hx, hz, hmin⟩
    have hle_Star : P.alFun x z lam rho₂ ≤ P.alFun xStar zStar lam rho₂ :=
      hmin xStar hopt.mem_X zStar hopt.mem_Z
    have hStar_eq : P.alFun xStar zStar lam rho₂ = P.alDualFun lam rho₁ := by
      rw [P.alFun_eq_obj_of_residual_zero hopt.residual_eq, hStarObj, heq]
    have hDual_le : P.alDualFun lam rho₁ ≤ P.alFun x z lam rho₁ :=
      P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx hz lam rho₁
    have hres0 : P.residual x z = 0 :=
      P.residual_eq_zero_of_alFun_le hlt (hle_Star.trans (hStar_eq ▸ hDual_le))
    refine ⟨⟨hx, hz, hres0⟩, fun x' z' hf' ↦ ?_⟩
    have hmin' := hmin x' hf'.1 z' hf'.2.1
    rwa [P.alFun_eq_obj_of_residual_zero hres0, P.alFun_eq_obj_of_residual_zero hf'.2.2] at hmin'

end Bridges

section ExactPenalizationThreshold

private def finSplitEquiv (N N₁ : ℕ) :
    Fin N ≃ {j : Fin N // j.val < N₁} ⊕ {j : Fin N // N₁ ≤ j.val} where
  toFun j := if h : j.val < N₁ then .inl ⟨j, h⟩ else .inr ⟨j, Nat.le_of_not_lt h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv j := by by_cases h : j.val < N₁ <;> simp [h]
  right_inv s := by
    rcases s with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [hj]
    · simp [Nat.not_lt_of_ge hj]

private def splitVec {N : ℕ} (N₁ : ℕ) (u : {j : Fin N // j.val < N₁} → ℝ)
    (w : {j : Fin N // N₁ ≤ j.val} → ℤ) : Fin N → ℝ :=
  fun j ↦ if hj : j.val < N₁ then u ⟨j, hj⟩ else (w ⟨j, Nat.le_of_not_lt hj⟩ : ℝ)

private def splitCont {N : ℕ} (N₁ : ℕ) (u : {j : Fin N // j.val < N₁} → ℝ) : Fin N → ℝ :=
  fun j ↦ if hj : j.val < N₁ then u ⟨j, hj⟩ else 0

private def splitInt {N : ℕ} (N₁ : ℕ) (w : {j : Fin N // N₁ ≤ j.val} → ℤ) : Fin N → ℝ :=
  fun j ↦ if hj : N₁ ≤ j.val then (w ⟨j, hj⟩ : ℝ) else 0

private lemma splitVec_eq_add {N N₁ : ℕ} (u : {j : Fin N // j.val < N₁} → ℝ)
    (w : {j : Fin N // N₁ ≤ j.val} → ℤ) :
    splitVec N₁ u w = splitCont N₁ u + splitInt N₁ w := by
  ext j
  by_cases hj : j.val < N₁
  · simp [splitVec, splitCont, splitInt, hj, Nat.not_le_of_lt hj]
  · simp [splitVec, splitCont, splitInt, hj, Nat.le_of_not_lt hj]

private lemma splitVec_eq_self {N N₁ : ℕ} {x : Fin N → ℝ} {w : {j : Fin N // N₁ ≤ j.val} → ℤ}
    (hw : ∀ j : {j : Fin N // N₁ ≤ j.val}, x j.1 = (w j : ℝ)) :
    splitVec N₁ (fun j ↦ x j.1) w = x := by
  ext j
  by_cases hj : j.val < N₁
  · simp [splitVec, hj]
  · simp [splitVec, hj, hw ⟨j, Nat.le_of_not_lt hj⟩]

private lemma splitVec_mem_milConstraintSet {K N N₁ : ℕ} (E : Matrix (Fin K) (Fin N) ℚ)
    (f : Fin K → ℚ) {u : {j : Fin N // j.val < N₁} → ℝ} {w : {j : Fin N // N₁ ≤ j.val} → ℤ}
    (hu : ∀ j, 0 ≤ u j) (hw : ∀ j, 0 ≤ w j)
    (hEq : E.map (Rat.cast : ℚ → ℝ) *ᵥ splitVec N₁ u w = fun i ↦ (f i : ℝ)) :
    splitVec N₁ u w ∈ milConstraintSet E f (trailingCoords N N₁) := by
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, hEq⟩
  · by_cases hlt : j.val < N₁
    · simpa [splitVec, hlt] using hu ⟨j, hlt⟩
    · have h0 : (0 : ℝ) ≤ ((w ⟨j, Nat.le_of_not_lt hlt⟩ : ℤ) : ℝ) := by
        exact_mod_cast hw ⟨j, Nat.le_of_not_lt hlt⟩
      simpa [splitVec, hlt] using h0
  · rw [mem_trailingCoords_iff] at hj
    exact ⟨w ⟨j, hj⟩, by simp [splitVec, Nat.not_lt_of_ge hj]⟩

private lemma dotProduct_splitCont {N N₁ : ℕ} (c : Fin N → ℝ)
    (u : {j : Fin N // j.val < N₁} → ℝ) :
    c ⬝ᵥ splitCont N₁ u = ∑ j : {j : Fin N // j.val < N₁}, c j.1 * u j := by
  rw [dotProduct, ← Equiv.sum_comp (finSplitEquiv N N₁).symm, Fintype.sum_sum_type]
  have h1 : ∑ j : {j : Fin N // j.val < N₁},
      c ((finSplitEquiv N N₁).symm (.inl j)) *
        splitCont N₁ u ((finSplitEquiv N N₁).symm (.inl j)) =
      ∑ j : {j : Fin N // j.val < N₁}, c j.1 * u j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [finSplitEquiv, splitCont, j.2]
  have h2 : ∑ j : {j : Fin N // N₁ ≤ j.val},
      c ((finSplitEquiv N N₁).symm (.inr j)) *
        splitCont N₁ u ((finSplitEquiv N N₁).symm (.inr j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      simp [finSplitEquiv, splitCont, Nat.not_lt_of_ge j.2]
  rw [h1, h2, add_zero]

private lemma mulVec_splitCont {K N N₁ : ℕ} (M : Matrix (Fin K) (Fin N) ℝ)
    (u : {j : Fin N // j.val < N₁} → ℝ) (i : Fin K) :
    (M *ᵥ splitCont N₁ u) i = ∑ j : {j : Fin N // j.val < N₁}, M i j.1 * u j :=
  dotProduct_splitCont (M i) u

private noncomputable def sliceLPMatrix {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (G : Matrix (Fin kZ) (Fin d) ℚ) (n₁ d₁ : ℕ) :
    Matrix (Fin kX ⊕ Fin kZ ⊕ Fin m)
      ({j : Fin n // j.val < n₁} ⊕ {k : Fin d // k.val < d₁}) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | .inl i, .inl j => (E i j.1 : ℝ)
    | .inl _, .inr _ => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl i), .inr k => (G i k.1 : ℝ)
    | .inr (.inr i), .inl j => P.aReal i j.1
    | .inr (.inr i), .inr k => P.bReal i k.1

private noncomputable def sliceLPRhs {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ)
    (G : Matrix (Fin kZ) (Fin d) ℚ) (h : Fin kZ → ℚ) (n₁ d₁ : ℕ)
    (wX : {j : Fin n // n₁ ≤ j.val} → ℤ) (wZ : {k : Fin d // d₁ ≤ k.val} → ℤ) :
    Fin kX ⊕ Fin kZ ⊕ Fin m → ℝ
  | .inl i => (f i : ℝ) - (E.map (Rat.cast : ℚ → ℝ) *ᵥ splitInt n₁ wX) i
  | .inr (.inl i) => (h i : ℝ) - (G.map (Rat.cast : ℚ → ℝ) *ᵥ splitInt d₁ wZ) i
  | .inr (.inr i) => -(P.aReal *ᵥ splitInt n₁ wX + P.bReal *ᵥ splitInt d₁ wZ) i

private noncomputable def sliceLPCost {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ d₁ : ℕ) :
    {j : Fin n // j.val < n₁} ⊕ {k : Fin d // k.val < d₁} → ℝ :=
  Sum.elim (fun j ↦ P.cReal j.1) (fun k ↦ P.gReal k.1)

private lemma sliceLPMatrix_mulVec_sub_rhs {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ)
    (G : Matrix (Fin kZ) (Fin d) ℚ) (h : Fin kZ → ℚ) (n₁ d₁ : ℕ)
    (wX : {j : Fin n // n₁ ≤ j.val} → ℤ) (wZ : {k : Fin d // d₁ ≤ k.val} → ℤ)
    (u : {j : Fin n // j.val < n₁} ⊕ {k : Fin d // k.val < d₁} → ℝ) :
    let x := splitVec n₁ (fun j ↦ u (.inl j)) wX
    let z := splitVec d₁ (fun k ↦ u (.inr k)) wZ
    (∀ i, (sliceLPMatrix P E G n₁ d₁ *ᵥ u - sliceLPRhs P E f G h n₁ d₁ wX wZ) (.inl i) =
      (E.map (Rat.cast : ℚ → ℝ) *ᵥ x) i - (f i : ℝ)) ∧
    (∀ i, (sliceLPMatrix P E G n₁ d₁ *ᵥ u - sliceLPRhs P E f G h n₁ d₁ wX wZ) (.inr (.inl i)) =
      (G.map (Rat.cast : ℚ → ℝ) *ᵥ z) i - (h i : ℝ)) ∧
    (∀ i, (sliceLPMatrix P E G n₁ d₁ *ᵥ u - sliceLPRhs P E f G h n₁ d₁ wX wZ) (.inr (.inr i)) =
      P.residual x z i) := by
  intro x z
  have hx : x = splitCont n₁ (fun j ↦ u (.inl j)) + splitInt n₁ wX := splitVec_eq_add _ _
  have hz : z = splitCont d₁ (fun k ↦ u (.inr k)) + splitInt d₁ wZ := splitVec_eq_add _ _
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hE : (sliceLPMatrix P E G n₁ d₁ *ᵥ u) (.inl i) =
        (E.map (Rat.cast : ℚ → ℝ) *ᵥ splitCont n₁ (fun j ↦ u (.inl j))) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        mulVec_splitCont (E.map (Rat.cast : ℚ → ℝ))]
      simp [sliceLPMatrix]
    simp only [Pi.sub_apply, hE, sliceLPRhs, hx, Matrix.mulVec_add, Pi.add_apply]
    ring
  · have hG : (sliceLPMatrix P E G n₁ d₁ *ᵥ u) (.inr (.inl i)) =
        (G.map (Rat.cast : ℚ → ℝ) *ᵥ splitCont d₁ (fun k ↦ u (.inr k))) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        mulVec_splitCont (G.map (Rat.cast : ℚ → ℝ))]
      simp [sliceLPMatrix]
    simp only [Pi.sub_apply, hG, sliceLPRhs, hz, Matrix.mulVec_add, Pi.add_apply]
    ring
  · have hAB : (sliceLPMatrix P E G n₁ d₁ *ᵥ u) (.inr (.inr i)) =
        (P.aReal *ᵥ splitCont n₁ (fun j ↦ u (.inl j))) i +
        (P.bReal *ᵥ splitCont d₁ (fun k ↦ u (.inr k))) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        mulVec_splitCont P.aReal, mulVec_splitCont P.bReal]
      simp [sliceLPMatrix]
    simp only [Pi.sub_apply, hAB, sliceLPRhs, P.residual_apply, hx, hz, Matrix.mulVec_add,
      Pi.add_apply]
    ring

private lemma sliceLP_isPrimalFeasible_iff {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (E : Matrix (Fin kX) (Fin n) ℚ) (f : Fin kX → ℚ)
    (G : Matrix (Fin kZ) (Fin d) ℚ) (h : Fin kZ → ℚ) (n₁ d₁ : ℕ)
    (wX : {j : Fin n // n₁ ≤ j.val} → ℤ) (wZ : {k : Fin d // d₁ ≤ k.val} → ℤ)
    (u : {j : Fin n // j.val < n₁} ⊕ {k : Fin d // k.val < d₁} → ℝ) :
    LinearProgramming.IsPrimalFeasible (sliceLPMatrix P E G n₁ d₁)
        (sliceLPRhs P E f G h n₁ d₁ wX wZ) u ↔
      (E.map (Rat.cast : ℚ → ℝ) *ᵥ splitVec n₁ (fun j ↦ u (.inl j)) wX = fun i ↦ (f i : ℝ)) ∧
      (G.map (Rat.cast : ℚ → ℝ) *ᵥ splitVec d₁ (fun k ↦ u (.inr k)) wZ = fun i ↦ (h i : ℝ)) ∧
      P.residual (splitVec n₁ (fun j ↦ u (.inl j)) wX)
        (splitVec d₁ (fun k ↦ u (.inr k)) wZ) = 0 ∧
      ∀ c, 0 ≤ u c := by
  obtain ⟨h1, h2, h3⟩ := sliceLPMatrix_mulVec_sub_rhs P E f G h n₁ d₁ wX wZ u
  rw [LinearProgramming.isPrimalFeasible_iff]
  constructor
  · rintro ⟨hEq, hu⟩
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, hu⟩
    · have hi := h1 i
      rw [Pi.sub_apply, congrFun hEq (.inl i), sub_self] at hi
      exact eq_of_sub_eq_zero hi.symm
    · have hi := h2 i
      rw [Pi.sub_apply, congrFun hEq (.inr (.inl i)), sub_self] at hi
      exact eq_of_sub_eq_zero hi.symm
    · have hi := h3 i
      rw [Pi.sub_apply, congrFun hEq (.inr (.inr i)), sub_self] at hi
      exact hi.symm
  · rintro ⟨hE, hG, hres, hu⟩
    refine ⟨sub_eq_zero.mp (funext fun r ↦ ?_), hu⟩
    rcases r with i | (i | i)
    · rw [h1 i, congrFun hE i, sub_self]; rfl
    · rw [h2 i, congrFun hG i, sub_self]; rfl
    · rw [h3 i, congrFun hres i]; rfl

private lemma sliceLPCost_dotProduct_add {m n d : ℕ} (P : TwoBlockMILP m n d) (n₁ d₁ : ℕ)
    (wX : {j : Fin n // n₁ ≤ j.val} → ℤ) (wZ : {k : Fin d // d₁ ≤ k.val} → ℤ)
    (u : {j : Fin n // j.val < n₁} ⊕ {k : Fin d // k.val < d₁} → ℝ) :
    sliceLPCost P n₁ d₁ ⬝ᵥ u + (P.cReal ⬝ᵥ splitInt n₁ wX + P.gReal ⬝ᵥ splitInt d₁ wZ) =
      P.obj (splitVec n₁ (fun j ↦ u (.inl j)) wX) (splitVec d₁ (fun k ↦ u (.inr k)) wZ) := by
  have hdot : sliceLPCost P n₁ d₁ ⬝ᵥ u =
      P.cReal ⬝ᵥ splitCont n₁ (fun j ↦ u (.inl j)) +
      P.gReal ⬝ᵥ splitCont d₁ (fun k ↦ u (.inr k)) := by
    rw [dotProduct, Fintype.sum_sum_type, dotProduct_splitCont, dotProduct_splitCont]
    simp [sliceLPCost]
  rw [hdot, P.obj_def, splitVec_eq_add, splitVec_eq_add, dotProduct_add, dotProduct_add]
  ring

private lemma exists_slice_multiplier_of_nonempty {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {n₁ d₁ : ℕ}
    {E : Matrix (Fin kX) (Fin n) ℚ} {f : Fin kX → ℚ}
    {G : Matrix (Fin kZ) (Fin d) ℚ} {h : Fin kZ → ℚ}
    (hPX : P.X = milConstraintSet E f (trailingCoords n n₁))
    (hPZ : P.Z = milConstraintSet G h (trailingCoords d d₁))
    {wX : {j : Fin n // n₁ ≤ j.val} → ℤ} {wZ : {k : Fin d // d₁ ≤ k.val} → ℤ}
    (hwX : ∀ j, 0 ≤ wX j) (hwZ : ∀ k, 0 ≤ wZ k)
    {x₀ : Fin n → ℝ} {z₀ : Fin d → ℝ}
    (h₀ : (x₀, z₀) ∈ P.CouplingFeasible)
    (hx₀w : ∀ j : {j : Fin n // n₁ ≤ j.val}, x₀ j.1 = (wX j : ℝ))
    (hz₀w : ∀ k : {k : Fin d // d₁ ≤ k.val}, z₀ k.1 = (wZ k : ℝ)) :
    ∃ ν : Fin m → ℝ, ∀ x ∈ P.X, ∀ z ∈ P.Z,
      (∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (wX j : ℝ)) →
      (∀ k : {k : Fin d // d₁ ≤ k.val}, z k.1 = (wZ k : ℝ)) →
      P.optVal + ν ⬝ᵥ P.residual x z ≤ P.obj x z := by
  let M := sliceLPMatrix P E G n₁ d₁
  let b := sliceLPRhs P E f G h n₁ d₁ wX wZ
  let cLP := sliceLPCost P n₁ d₁
  let constObj := P.cReal ⬝ᵥ splitInt n₁ wX + P.gReal ⬝ᵥ splitInt d₁ wZ
  have hx₀_mem := hPX ▸ h₀.1
  have hz₀_mem := hPZ ▸ h₀.2.1
  rw [mem_milConstraintSet_iff] at hx₀_mem hz₀_mem
  have hfeas : ∃ u, LinearProgramming.IsPrimalFeasible M b u := by
    refine ⟨Sum.elim (fun j ↦ x₀ j.1) (fun k ↦ z₀ k.1), ?_⟩
    rw [sliceLP_isPrimalFeasible_iff]
    refine ⟨?_, ?_, ?_, Sum.rec (fun j ↦ hx₀_mem.1 j.1) (fun k ↦ hz₀_mem.1 k.1)⟩
    · simpa [splitVec_eq_self hx₀w] using hx₀_mem.2.2
    · simpa [splitVec_eq_self hz₀w] using hz₀_mem.2.2
    · simpa [splitVec_eq_self hx₀w, splitVec_eq_self hz₀w] using h₀.2.2
  have hu_feasible : ∀ u, LinearProgramming.IsPrimalFeasible M b u →
      (splitVec n₁ (fun j ↦ u (.inl j)) wX,
        splitVec d₁ (fun k ↦ u (.inr k)) wZ) ∈ P.CouplingFeasible := by
    intro u hu
    rw [sliceLP_isPrimalFeasible_iff] at hu
    refine ⟨hPX ▸ splitVec_mem_milConstraintSet E f (fun j ↦ hu.2.2.2 (.inl j)) hwX hu.1,
      hPZ ▸ splitVec_mem_milConstraintSet G h (fun k ↦ hu.2.2.2 (.inr k)) hwZ hu.2.1,
      hu.2.2.1⟩
  have hbdd : BddBelow ((cLP ⬝ᵥ ·) '' {u | LinearProgramming.IsPrimalFeasible M b u}) := by
    refine ⟨P.optVal - constObj, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hopt := P.optVal_le_of_feasible hA (hu_feasible u hu)
    linarith [sliceLPCost_dotProduct_add P n₁ d₁ wX wZ u]
  obtain ⟨uStar, yStar, huStar, hyStar, hEq⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_eq_of_bddBelow hfeas hbdd
  refine ⟨fun i ↦ yStar (.inr (.inr i)), fun x hx z hz hxw hzw ↦ ?_⟩
  let u := Sum.elim (fun j : {j : Fin n // j.val < n₁} ↦ x j.1)
    (fun k : {k : Fin d // k.val < d₁} ↦ z k.1)
  have hx_mem := hPX ▸ hx
  have hz_mem := hPZ ▸ hz
  rw [mem_milConstraintSet_iff] at hx_mem hz_mem
  have hu0 : ∀ c, 0 ≤ u c := Sum.rec (fun j ↦ hx_mem.1 j.1) (fun k ↦ hz_mem.1 k.1)
  have hMul_le : yStar ⬝ᵥ (M *ᵥ u) ≤ cLP ⬝ᵥ u := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_right (hyStar.isDualFeasible.le c) (hu0 c)
  have hSub : yStar ⬝ᵥ (M *ᵥ u - b) = (fun i ↦ yStar (.inr (.inr i))) ⬝ᵥ P.residual x z := by
    obtain ⟨h1, h2, h3⟩ := sliceLPMatrix_mulVec_sub_rhs P E f G h n₁ d₁ wX wZ u
    have hx_eq : splitVec n₁ (fun j ↦ u (.inl j)) wX = x := splitVec_eq_self hxw
    have hz_eq : splitVec d₁ (fun k ↦ u (.inr k)) wZ = z := splitVec_eq_self hzw
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hs1 : ∑ i : Fin kX, yStar (.inl i) * (M *ᵥ u - b) (.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [h1 i, hx_eq, congrFun hx_mem.2.2 i, sub_self, mul_zero]
    have hs2 : ∑ i : Fin kZ, yStar (.inr (.inl i)) * (M *ᵥ u - b) (.inr (.inl i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [h2 i, hz_eq, congrFun hz_mem.2.2 i, sub_self, mul_zero]
    have hs3 : ∑ i : Fin m, yStar (.inr (.inr i)) * (M *ᵥ u - b) (.inr (.inr i)) =
        (fun i ↦ yStar (.inr (.inr i))) ⬝ᵥ P.residual x z :=
      Finset.sum_congr rfl fun i _ ↦ by rw [h3 i, hx_eq, hz_eq]
    rw [hs1, hs2, hs3, zero_add, zero_add]
  have hDotSplit : yStar ⬝ᵥ (M *ᵥ u) = yStar ⬝ᵥ b + yStar ⬝ᵥ (M *ᵥ u - b) := by
    rw [← dotProduct_add, add_sub_cancel]
  have hObj_u : cLP ⬝ᵥ u + constObj = P.obj x z := by
    dsimp only [cLP, constObj]
    rw [← splitVec_eq_self hxw, ← splitVec_eq_self hzw]
    exact sliceLPCost_dotProduct_add P n₁ d₁ wX wZ u
  have hStar_opt : P.optVal ≤ cLP ⬝ᵥ uStar + constObj := by
    dsimp only [cLP, constObj]
    rw [sliceLPCost_dotProduct_add P n₁ d₁ wX wZ uStar]
    exact P.optVal_le_of_feasible hA (hu_feasible uStar huStar.isPrimalFeasible)
  have hyb : yStar ⬝ᵥ b = cLP ⬝ᵥ uStar := (dotProduct_comm yStar b).trans hEq.symm
  linarith

private lemma exists_slice_rhoBar {m n d kX kZ : ℕ} (P : TwoBlockMILP m n d)
    (hA : P.IsAssumption21) {n₁ d₁ : ℕ}
    {E : Matrix (Fin kX) (Fin n) ℚ} {f : Fin kX → ℚ}
    {G : Matrix (Fin kZ) (Fin d) ℚ} {h : Fin kZ → ℚ}
    (hPX : P.X = milConstraintSet E f (trailingCoords n n₁))
    (hPZ : P.Z = milConstraintSet G h (trailingCoords d d₁))
    (lam : Fin m → ℝ) (w : ({j : Fin n // n₁ ≤ j.val} → ℤ) × ({k : Fin d // d₁ ≤ k.val} → ℤ)) :
    ∃ rhoBar > 0, ∀ rho ≥ rhoBar, ∀ x ∈ P.X, ∀ z ∈ P.Z,
      (∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (w.1 j : ℝ)) →
      (∀ k : {k : Fin d // d₁ ≤ k.val}, z k.1 = (w.2 k : ℝ)) →
      P.optVal ≤ P.alFun x z lam rho ∧
        (P.residual x z ≠ 0 → P.optVal < P.alFun x z lam rho) := by
  let Y : Set ((Fin n → ℝ) × (Fin d → ℝ)) :=
    (P.X ×ˢ P.Z) ∩ {p | (∀ j : {j : Fin n // n₁ ≤ j.val}, p.1 j.1 = (w.1 j : ℝ)) ∧
      (∀ k : {k : Fin d // d₁ ≤ k.val}, p.2 k.1 = (w.2 k : ℝ))}
  by_cases hY : Y.Nonempty
  · have ⟨⟨x₀, z₀⟩, ⟨hx₀, hz₀⟩, hx₀w, hz₀w⟩ := hY
    have hx₀_mem := hPX ▸ hx₀
    have hz₀_mem := hPZ ▸ hz₀
    rw [mem_milConstraintSet_iff] at hx₀_mem hz₀_mem
    have hw1 : ∀ j : {j : Fin n // n₁ ≤ j.val}, 0 ≤ w.1 j := fun j ↦ by
      have h0 : (0 : ℝ) ≤ (w.1 j : ℝ) := hx₀w j ▸ hx₀_mem.1 j.1
      exact_mod_cast h0
    have hw2 : ∀ k : {k : Fin d // d₁ ≤ k.val}, 0 ≤ w.2 k := fun k ↦ by
      have h0 : (0 : ℝ) ≤ (w.2 k : ℝ) := hz₀w k ▸ hz₀_mem.1 k.1
      exact_mod_cast h0
    by_cases hS : (Y ∩ {p | P.residual p.1 p.2 = 0}).Nonempty
    · obtain ⟨⟨x₁, z₁⟩, ⟨⟨hx₁, hz₁⟩, hx₁w, hz₁w⟩, hres₁⟩ := hS
      obtain ⟨ν, hν⟩ := exists_slice_multiplier_of_nonempty P hA hPX hPZ hw1 hw2
        ⟨hx₁, hz₁, hres₁⟩ hx₁w hz₁w
      refine ⟨‖lam + ν‖ + 1, by positivity, fun rho hrho x hx z hz hxw hzw ↦ ?_⟩
      have hobj := hν x hx z hz hxw hzw
      have hholder : -(‖lam + ν‖ * l1Norm (P.residual x z)) ≤ (lam + ν) ⬝ᵥ P.residual x z :=
        (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm (lam + ν) (P.residual x z))).1
      have hlam_add : lam ⬝ᵥ P.residual x z =
          (lam + ν) ⬝ᵥ P.residual x z - ν ⬝ᵥ P.residual x z := by
        rw [add_dotProduct]; ring
      have hmain : P.optVal + l1Norm (P.residual x z) ≤ P.alFun x z lam rho := by
        rw [P.alFun_def, hlam_add]
        have hmul : (‖lam + ν‖ + 1) * l1Norm (P.residual x z) ≤ rho * l1Norm (P.residual x z) :=
          mul_le_mul_of_nonneg_right hrho (l1Norm_nonneg _)
        linarith
      refine ⟨by linarith [l1Norm_nonneg (P.residual x z)], fun hne ↦ ?_⟩
      have hl1_pos : 0 < l1Norm (P.residual x z) :=
        lt_of_le_of_ne (l1Norm_nonneg _) (fun heq ↦ hne (l1Norm_eq_zero.mp heq.symm))
      linarith
    · have hYcp : IsCompact Y := by
        refine (hA.compact_X.prod hA.compact_Z).inter_right ?_
        rw [show {p : (Fin n → ℝ) × (Fin d → ℝ) |
            (∀ j : {j : Fin n // n₁ ≤ j.val}, p.1 j.1 = (w.1 j : ℝ)) ∧
            (∀ k : {k : Fin d // d₁ ≤ k.val}, p.2 k.1 = (w.2 k : ℝ))} =
            (⋂ j : {j : Fin n // n₁ ≤ j.val}, {p | p.1 j.1 = (w.1 j : ℝ)}) ∩
            (⋂ k : {k : Fin d // d₁ ≤ k.val}, {p | p.2 k.1 = (w.2 k : ℝ)}) from
          Set.ext fun p ↦ by simp]
        exact (isClosed_iInter fun j ↦ isClosed_eq
          ((continuous_apply j.1).comp continuous_fst) continuous_const).inter
          (isClosed_iInter fun k ↦ isClosed_eq
          ((continuous_apply k.1).comp continuous_snd) continuous_const)
      have hcont_l1 : Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦ l1Norm (P.residual p.1 p.2) :=
        continuous_l1Norm.comp P.continuous_residual_prod
      have hcont_obj : Continuous fun p : (Fin n → ℝ) × (Fin d → ℝ) ↦
          P.obj p.1 p.2 + lam ⬝ᵥ P.residual p.1 p.2 :=
        P.continuous_obj_prod.add
          ((continuous_dotProduct_const_local lam).comp P.continuous_residual_prod)
      obtain ⟨p₀, hp₀Y, hp₀min⟩ := hYcp.exists_isMinOn hY hcont_l1.continuousOn
      obtain ⟨p₁, hp₁Y, hp₁min⟩ := hYcp.exists_isMinOn hY hcont_obj.continuousOn
      have hδ_pos : 0 < l1Norm (P.residual p₀.1 p₀.2) := by
        refine lt_of_le_of_ne (l1Norm_nonneg _) (fun heq ↦ hS ⟨p₀, hp₀Y, ?_⟩)
        exact l1Norm_eq_zero.mp heq.symm
      let δ := l1Norm (P.residual p₀.1 p₀.2)
      let m_w := P.obj p₁.1 p₁.2 + lam ⬝ᵥ P.residual p₁.1 p₁.2
      let rhoBar := max 1 ((P.optVal - m_w + 1) / δ)
      refine ⟨rhoBar, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        fun rho hrho x hx z hz hxw hzw ↦ ?_⟩
      have hpY : (x, z) ∈ Y := ⟨⟨hx, hz⟩, hxw, hzw⟩
      have hδ_le : δ ≤ l1Norm (P.residual x z) := hp₀min hpY
      have hm_le : m_w ≤ P.obj x z + lam ⬝ᵥ P.residual x z := hp₁min hpY
      have hrho_pos : 0 ≤ rho := (le_trans zero_le_one (le_max_left _ _)).trans hrho
      have hrho_div : (P.optVal - m_w + 1) / δ ≤ rho := (le_max_right _ _).trans hrho
      have hmul : P.optVal - m_w + 1 ≤ rho * δ := by
        calc P.optVal - m_w + 1
            = ((P.optVal - m_w + 1) / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
          _ ≤ rho * δ := mul_le_mul_of_nonneg_right hrho_div hδ_pos.le
      have hmul2 : rho * δ ≤ rho * l1Norm (P.residual x z) :=
        mul_le_mul_of_nonneg_left hδ_le hrho_pos
      have hgt : P.optVal + 1 ≤ P.alFun x z lam rho := by
        rw [P.alFun_def]
        linarith
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  · refine ⟨1, zero_lt_one, fun _ _ x hx z hz hxw hzw ↦ ?_⟩
    exact False.elim (hY ⟨(x, z), ⟨hx, hz⟩, hxw, hzw⟩)

private lemma exists_finset_intSlice_bound {K N N₁ : ℕ} {S : Set (Fin N → ℝ)}
    (hSc : IsCompact S) {E : Matrix (Fin K) (Fin N) ℚ} {f : Fin K → ℚ}
    (hS : S = milConstraintSet E f (trailingCoords N N₁)) :
    ∃ W : Finset ({j : Fin N // N₁ ≤ j.val} → ℤ),
      ∀ x ∈ S, ∃ w ∈ W, ∀ j : {j : Fin N // N₁ ≤ j.val}, x j.1 = (w j : ℝ) := by
  classical
  obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall (0 : Fin N → ℝ)
  let B : ℤ := (Nat.ceil R : ℤ)
  refine ⟨Fintype.piFinset fun _ ↦ Finset.Icc 0 B, fun x hx ↦ ?_⟩
  have hx_mem := hS ▸ hx
  rw [mem_milConstraintSet_iff, mem_mixedIntPoints_iff] at hx_mem
  have hex : ∀ j : {j : Fin N // N₁ ≤ j.val}, ∃ z : ℤ, (z : ℝ) = x j.1 :=
    fun j ↦ hx_mem.2.1 j.1 j.2
  choose w hw using hex
  refine ⟨w, Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, fun j ↦ (hw j).symm⟩
  · have h0 : (0 : ℝ) ≤ (w j : ℝ) := hw j ▸ hx_mem.1 j.1
    exact_mod_cast h0
  · have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hcoord : x j.1 ≤ R :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm x j.1).trans hnorm)
    have hceil : R ≤ (B : ℝ) := by simpa [B] using Nat.le_ceil R
    exact Int.cast_le.mp ((hw j).symm ▸ hcoord.trans hceil)

end ExactPenalizationThreshold

section MainTheorems

variable {m n d : ℕ} (P : TwoBlockMILP m n d)

/-- **Exact penalization theorem (Feizollahi–Ahmed–Sun)**: under `P.IsAssumption21`, for every
multiplier vector `lam : Fin m → ℝ` there exists a finite positive threshold `rhoBar > 0` such that
for all `rho ≥ rhoBar`, `(lam, rho)` supports exact penalization and achieves zero duality gap
`P.alDualFun lam rho = P.optVal`. -/
theorem exists_exactPenalization_threshold (hA : P.IsAssumption21) (lam : Fin m → ℝ) :
    ∃ rhoBar > 0, ∀ rho ≥ rhoBar,
      P.PairSupportsExactPenalization lam rho ∧ P.alDualFun lam rho = P.optVal := by
  classical
  obtain ⟨n₁, kX, E, f, _, hPX⟩ := isMILRepresentable_iff.mp hA.mil_X
  obtain ⟨d₁, kZ, G, h, _, hPZ⟩ := isMILRepresentable_iff.mp hA.mil_Z
  obtain ⟨WX, hWX⟩ := exists_finset_intSlice_bound hA.compact_X hPX
  obtain ⟨WZ, hWZ⟩ := exists_finset_intSlice_bound hA.compact_Z hPZ
  let W := WX ×ˢ WZ
  have hW_ne : W.Nonempty := by
    obtain ⟨⟨x₀, z₀⟩, hx₀⟩ := hA.feasible
    obtain ⟨wX, hwX, _⟩ := hWX x₀ hx₀.1
    obtain ⟨wZ, hwZ, _⟩ := hWZ z₀ hx₀.2.1
    exact ⟨(wX, wZ), Finset.mem_product.mpr ⟨hwX, hwZ⟩⟩
  have hslice : ∀ w : ({j : Fin n // n₁ ≤ j.val} → ℤ) × ({k : Fin d // d₁ ≤ k.val} → ℤ),
      ∃ rhoBar > 0, ∀ rho ≥ rhoBar, ∀ x ∈ P.X, ∀ z ∈ P.Z,
        (∀ j : {j : Fin n // n₁ ≤ j.val}, x j.1 = (w.1 j : ℝ)) →
        (∀ k : {k : Fin d // d₁ ≤ k.val}, z k.1 = (w.2 k : ℝ)) →
        P.optVal ≤ P.alFun x z lam rho ∧
          (P.residual x z ≠ 0 → P.optVal < P.alFun x z lam rho) :=
    fun w ↦ P.exists_slice_rhoBar hA hPX hPZ lam w
  choose rhoW hrhoW_pos hrhoW_spec using hslice
  let rhoBar := W.sup' hW_ne rhoW
  obtain ⟨w₀, hw₀⟩ := hW_ne
  refine ⟨rhoBar, lt_of_lt_of_le (hrhoW_pos w₀) (Finset.le_sup' rhoW hw₀), fun rho hrho ↦ ?_⟩
  have hpt : ∀ x ∈ P.X, ∀ z ∈ P.Z,
      P.optVal ≤ P.alFun x z lam rho ∧
        (P.residual x z ≠ 0 → P.optVal < P.alFun x z lam rho) := by
    intro x hx z hz
    obtain ⟨wX, hwX, hxw⟩ := hWX x hx
    obtain ⟨wZ, hwZ, hzw⟩ := hWZ z hz
    have hwW : (wX, wZ) ∈ W := Finset.mem_product.mpr ⟨hwX, hwZ⟩
    exact hrhoW_spec (wX, wZ) rho ((Finset.le_sup' rhoW hwW).trans hrho) x hx z hz hxw hzw
  have hdual : P.alDualFun lam rho = P.optVal :=
    le_antisymm
      (P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho)
      (P.le_alDualFun_of_forall (P.nonempty_X hA) (P.nonempty_Z hA) fun x hx z hz ↦
        (hpt x hx z hz).1)
  refine ⟨?_, hdual⟩
  obtain ⟨xStar, zStar, hopt⟩ := P.exists_isPrimalOptimal hA
  have hStarObj : P.obj xStar zStar = P.optVal :=
    ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hopt).2
  rw [pairSupportsExactPenalization_iff]
  ext ⟨x, z⟩
  simp only [mem_primalArgmin_iff, mem_alArgmin_iff]
  constructor
  · intro hxz
    have hxzObj : P.obj x z = P.optVal :=
      ((P.isPrimalOptimal_iff_obj_eq_optVal hA).mp hxz).2
    refine ⟨hxz.mem_X, hxz.mem_Z, fun x' hx' z' hz' ↦ ?_⟩
    rw [P.alFun_eq_obj_of_residual_zero hxz.residual_eq, hxzObj]
    exact (hpt x' hx' z' hz').1
  · rintro ⟨hx, hz, hmin⟩
    have hle_Star : P.alFun x z lam rho ≤ P.optVal := by
      rw [← hStarObj, ← P.alFun_eq_obj_of_residual_zero hopt.residual_eq lam rho]
      exact hmin xStar hopt.mem_X zStar hopt.mem_Z
    have hres0 : P.residual x z = 0 := by
      by_contra hne
      linarith [(hpt x hx z hz).2 hne]
    refine ⟨⟨hx, hz, hres0⟩, fun x' z' hf' ↦ ?_⟩
    have hmin' := hmin x' hf'.1 z' hf'.2.1
    rwa [P.alFun_eq_obj_of_residual_zero hres0, P.alFun_eq_obj_of_residual_zero hf'.2.2] at hmin'

/-- Under `P.IsAssumption21`, every multiplier `lam : Fin m → ℝ` supports exact penalization. -/
theorem supportsExactPenalization_of_assumption21 (hA : P.IsAssumption21)
    (lam : Fin m → ℝ) : P.SupportsExactPenalization lam := by
  rw [supportsExactPenalization_iff]
  obtain ⟨rhoBar, hpos, hspec⟩ := P.exists_exactPenalization_threshold hA lam
  exact ⟨rhoBar, hpos, fun rho hrho ↦ (hspec rho hrho).1⟩

/-- Strong augmented Lagrangian duality: under `P.IsAssumption21`, the augmented Lagrangian dual
optimal value equals the primal optimal value `P.optVal`. -/
theorem alDualOptVal_eq_optVal (hA : P.IsAssumption21) : P.alDualOptVal = P.optVal := by
  rw [alDualOptVal_def]
  obtain ⟨rhoBar, hpos, hspec⟩ := P.exists_exactPenalization_threshold hA 0
  have heq := (hspec rhoBar le_rfl).2
  refine IsGreatest.csSup_eq ⟨⟨0, rhoBar, hpos, heq.symm⟩, ?_⟩
  rintro _ ⟨lam, rho, _, rfl⟩
  exact P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho

/-- Under `P.IsAssumption21`, a pair `(lam, rho)` belongs to `P.dualOptSet` if and only if
`0 ≤ rho` and `P.alDualFun lam rho = P.optVal`. -/
theorem mem_dualOptSet_iff_eq_optVal (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} :
    (lam, rho) ∈ P.dualOptSet ↔ 0 ≤ rho ∧ P.alDualFun lam rho = P.optVal := by
  rw [mem_dualOptSet_iff]
  constructor
  · rintro ⟨hrho, hmax⟩
    refine ⟨hrho, le_antisymm
      (P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho) ?_⟩
    obtain ⟨rhoBar, hpos, hspec⟩ := P.exists_exactPenalization_threshold hA 0
    have hopt := hmax 0 rhoBar hpos.le
    rwa [(hspec rhoBar le_rfl).2] at hopt
  · rintro ⟨hrho, heq⟩
    refine ⟨hrho, fun lam' rho' _ ↦ ?_⟩
    rw [heq]
    exact P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam' rho'

/-- Under `P.IsAssumption21`, the augmented Lagrangian dual optimal set `P.dualOptSet` is
nonempty. -/
theorem nonempty_dualOptSet (hA : P.IsAssumption21) : P.dualOptSet.Nonempty := by
  obtain ⟨rhoBar, hpos, hspec⟩ := P.exists_exactPenalization_threshold hA 0
  exact ⟨(0, rhoBar), (P.mem_dualOptSet_iff_eq_optVal hA).mpr ⟨hpos.le, (hspec rhoBar le_rfl).2⟩⟩

/-- Exact penalization at `(lam, rho)` with `0 ≤ rho` implies dual optimality
`(lam, rho) ∈ P.dualOptSet`. -/
theorem pairSupportsExactPenalization_imp_dualOpt (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} (hrho : 0 ≤ rho)
    (h : P.PairSupportsExactPenalization lam rho) :
    (lam, rho) ∈ P.dualOptSet :=
  P.mem_dualOptSet_of_pairSupportsExactPenalization hA hrho h

/-- Characterization of zero augmented Lagrangian duality gap via the global perturbation
inequality: under `P.IsAssumption21`, `P.alDualFun lam rho = P.optVal` holds if and only if
`((P.optVal + lam ⬝ᵥ u - rho * l1Norm u : ℝ) : EReal) ≤ P.pPerturbEReal u` for all
`u : Fin m → ℝ`. -/
theorem alDualFun_eq_optVal_iff_forall_pPerturbEReal (hA : P.IsAssumption21)
    (lam : Fin m → ℝ) (rho : ℝ) :
    P.alDualFun lam rho = P.optVal ↔
      ∀ u : Fin m → ℝ,
        ((P.optVal + lam ⬝ᵥ u - rho * l1Norm u : ℝ) : EReal) ≤ P.pPerturbEReal u := by
  constructor
  · intro heq u
    rw [P.le_pPerturbEReal_iff]
    intro x hx z hz hres
    rw [EReal.coe_le_coe_iff]
    have hu : u = -P.residual x z := eq_neg_of_add_eq_zero_right hres
    have hal := P.alDualFun_le_alFun hA.compact_X hA.compact_Z hx hz lam rho
    rw [heq, P.alFun_def] at hal
    rw [hu, dotProduct_neg, l1Norm_neg]
    linarith
  · intro hpert
    refine le_antisymm (P.alDualFun_le_optVal hA.feasible hA.compact_X hA.compact_Z lam rho) ?_
    refine P.le_alDualFun_of_forall (P.nonempty_X hA) (P.nonempty_Z hA) fun x hx z hz ↦ ?_
    have hpu := hpert (-P.residual x z)
    rw [P.le_pPerturbEReal_iff] at hpu
    have hle := hpu x hx z hz (add_neg_cancel _)
    rw [EReal.coe_le_coe_iff, dotProduct_neg, l1Norm_neg] at hle
    rw [P.alFun_def]
    linarith

/-- Characterization of `P.dualOptSet` via the global perturbation inequality: under
`P.IsAssumption21`, `(lam, rho) ∈ P.dualOptSet` holds if and only if `0 ≤ rho` and the
perturbation inequality holds for all `u : Fin m → ℝ`. -/
theorem dualOptSet_iff_forall_pPerturbEReal (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} :
    (lam, rho) ∈ P.dualOptSet ↔
      0 ≤ rho ∧ ∀ u : Fin m → ℝ,
        ((P.optVal + lam ⬝ᵥ u - rho * l1Norm u : ℝ) : EReal) ≤ P.pPerturbEReal u := by
  rw [P.mem_dualOptSet_iff_eq_optVal hA, P.alDualFun_eq_optVal_iff_forall_pPerturbEReal hA]

/-- Dual optimality `(lam, rho) ∈ P.dualOptSet` implies the local perturbation inequality on
`closedL1Ball 0 r` for a positive radius `r > 0`. -/
theorem exists_pos_ball_pPerturbEReal_of_mem_dualOptSet (hA : P.IsAssumption21)
    {lam : Fin m → ℝ} {rho : ℝ} (h : (lam, rho) ∈ P.dualOptSet) :
    ∃ r > 0, ∀ u ∈ closedL1Ball (0 : Fin m → ℝ) r,
      ((P.optVal + lam ⬝ᵥ u - rho * l1Norm u : ℝ) : EReal) ≤ P.pPerturbEReal u :=
  ⟨1, zero_lt_one, fun u _ ↦ ((P.dualOptSet_iff_forall_pPerturbEReal hA).mp h).2 u⟩

end MainTheorems

end TwoBlockMILP

end Papers.arxiv_2102_11980
