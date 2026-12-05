module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02191.BilateralProcess

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# State-Space Reduction and Semicirculant Transform on $\mathbb{Z} \setminus \{0\}$

Formalizes the state-space reduction $(B(t), \mathbf{f}(t))$ and semicirculant similarity
transform $(D^*, (D^*)^{-1}, B^*(t))$ from Section 3 of Satin, Razumchik, Zeifman, and Kovalev,
*Upper bound on the rate of convergence and truncation bound for non-homogeneous birth and death
processes on $\mathbb{Z}$*, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.IntNonzero`, `negOne`, `posOne`, `nextUp`, `nextDown`:
  excised state space $\mathbb{Z} \setminus \{0\}$ and adjacent-state shifts skipping `0`.
* `Papers.arxiv_2110_02191.reducedVecCLM`, `diffOfReducedVecCLM`, `probOfReducedVec`,
  `norm_sub_le_two_norm_reducedVec`: reduction $\mathbf{p} \mapsto \mathbf{z}$ to
  $\ell^1(\mathbb{Z} \setminus \{0\})$ and mass-preserving reconstruction.
* `Papers.arxiv_2110_02191.reducedEntry`, `reducedOp`, `forcingVec`,
  `isStronglyIntegrableLinearOn_reducedOp`, `integrableOn_forcingVec`,
  `reducedVec_eq_add_intervalIntegral`, `reducedVec_sub_eq_add_intervalIntegral`:
  the reduced operator $B(t)$, forcing vector $\mathbf{f}(t)$, and reduced integral equations.
* `Papers.arxiv_2110_02191.semicirculantInvEntry`, `semicirculantInvOp`, `tailSumEntry`,
  `norm_semicirculantInvOp_eq`, `norm_diffOfReducedVec_semicirculantInvOp_le`,
  `tailSumEntry_semicirculantInvOp`, `eq_semicirculantInvOp_of_eq_tailSumEntry`,
  `semicirculant_power_series_sign_erratum`: the semicirculant map $D^*$ and its bounded
  inverse $(D^*)^{-1}$.
* `Papers.arxiv_2110_02191.transformedEntry`, `transformedOp`, `transformedForcingVec`,
  `transformedEntry_nonneg_of_ne`, `norm_transformedOp_le`,
  `semicirculantInvOp_comp_transformedOp`, `semicirculantInvOp_transformedForcingVec`:
  the transformed Metzler operator $B^*(t)$ and similarity intertwining
  $(D^*)^{-1} B^*(t) = B(t) (D^*)^{-1}$.

## Source correspondence

* Section 3 (`srzk_2021_10_15.tex:471-716`):
  - State-space reduction and inhomogeneous/homogeneous reduced systems: `reducedVecCLM`,
    `diffOfReducedVecCLM`, `probOfReducedVec`, `reducedOp`, `forcingVec`,
    `reducedVec_eq_add_intervalIntegral`, `reducedVec_sub_eq_add_intervalIntegral`.
  - Semicirculant transform $D^*$ and inverse $(D^*)^{-1}$: `tailSumEntry`,
    `semicirculantInvOp`, `tailSumEntry_semicirculantInvOp`,
    `eq_semicirculantInvOp_of_eq_tailSumEntry`, `semicirculant_power_series_sign_erratum`.
  - Transformed operator $B^*(t) = D^* B(t) (D^*)^{-1}$ and off-diagonal nonnegativity:
    `transformedOp`, `transformedEntry_nonneg_of_ne`, `semicirculantInvOp_comp_transformedOp`.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Section 1: Excised integer index $\mathbb{Z} \setminus \{0\}$ -/

section IntNonzero

/-- Excised integer index type $\mathbb{Z} \setminus \{0\}$. -/
abbrev IntNonzero := {k : ℤ // k ≠ 0}

/-- State `-1` in `IntNonzero`. -/
def negOne : IntNonzero := ⟨-1, by decide⟩

/-- State `1` in `IntNonzero`. -/
def posOne : IntNonzero := ⟨1, by decide⟩

/-- Underlying integer of `negOne` is `-1`. -/
@[simp, grind =] theorem negOne_val : negOne.1 = -1 := by rfl

/-- Underlying integer of `posOne` is `1`. -/
@[simp, grind =] theorem posOne_val : posOne.1 = 1 := by rfl

/-- `negOne ≠ posOne`. -/
@[simp] theorem negOne_ne_posOne : negOne ≠ posOne :=
  fun h ↦ absurd (congrArg Subtype.val h) (by simp)

/-- `posOne ≠ negOne`. -/
@[simp] theorem posOne_ne_negOne : posOne ≠ negOne := negOne_ne_posOne.symm

/-- Nonemptiness witness for `IntNonzero`. -/
theorem nonempty_intNonzero : Nonempty IntNonzero := ⟨posOne⟩

/-- Upward successor in $\mathbb{Z} \setminus \{0\}$, sending `-1 ↦ 1` and `k ↦ k + 1` otherwise.
-/
def nextUp (k : IntNonzero) : IntNonzero :=
  if h : k.1 = -1 then posOne else ⟨k.1 + 1, by have hk := k.2; omega⟩

/-- Downward predecessor in $\mathbb{Z} \setminus \{0\}$, sending `1 ↦ -1` and `k ↦ k - 1`
otherwise. -/
def nextDown (k : IntNonzero) : IntNonzero :=
  if h : k.1 = 1 then negOne else ⟨k.1 - 1, by have hk := k.2; omega⟩

/-- Underlying integer value of `nextUp k`. -/
theorem nextUp_val (k : IntNonzero) : (nextUp k).1 = if k.1 = -1 then 1 else k.1 + 1 := by
  dsimp [nextUp]; split_ifs <;> simp

/-- Underlying integer value of `nextDown k`. -/
theorem nextDown_val (k : IntNonzero) : (nextDown k).1 = if k.1 = 1 then -1 else k.1 - 1 := by
  dsimp [nextDown]; split_ifs <;> simp

/-- `nextUp negOne = posOne`. -/
@[simp] theorem nextUp_negOne : nextUp negOne = posOne := by ext; simp [nextUp_val]

/-- `nextDown posOne = negOne`. -/
@[simp] theorem nextDown_posOne : nextDown posOne = negOne := by ext; simp [nextDown_val]

/-- `nextUp (nextDown k) = k`. -/
@[simp] theorem nextUp_nextDown (k : IntNonzero) : nextUp (nextDown k) = k := by
  ext; rw [nextUp_val, nextDown_val]; have hk := k.2; split_ifs <;> omega

/-- `nextDown (nextUp k) = k`. -/
@[simp] theorem nextDown_nextUp (k : IntNonzero) : nextDown (nextUp k) = k := by
  ext; rw [nextDown_val, nextUp_val]; have hk := k.2; split_ifs <;> omega

/-- `nextUp` is injective. -/
theorem nextUp_injective : Function.Injective nextUp :=
  fun _ _ h ↦ by simpa using congrArg nextDown h

/-- `nextDown` is injective. -/
theorem nextDown_injective : Function.Injective nextDown :=
  fun _ _ h ↦ by simpa using congrArg nextUp h

/-- `nextUp j = nextUp k ↔ j = k`. -/
@[simp] theorem nextUp_inj {j k : IntNonzero} : nextUp j = nextUp k ↔ j = k :=
  nextUp_injective.eq_iff

/-- `nextDown j = nextDown k ↔ j = k`. -/
@[simp] theorem nextDown_inj {j k : IntNonzero} : nextDown j = nextDown k ↔ j = k :=
  nextDown_injective.eq_iff

/-- `nextUp j = k ↔ j = nextDown k`. -/
theorem nextUp_eq_iff_eq_nextDown {j k : IntNonzero} : nextUp j = k ↔ j = nextDown k :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩

/-- `nextDown j = k ↔ j = nextUp k`. -/
theorem nextDown_eq_iff_eq_nextUp {j k : IntNonzero} : nextDown j = k ↔ j = nextUp k :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩

/-- For positive `k`, `(nextUp k).1 = k.1 + 1`. -/
theorem nextUp_val_of_pos {k : IntNonzero} (hk : 0 < k.1) : (nextUp k).1 = k.1 + 1 := by
  rw [nextUp_val, ite_eq_right (by omega)]

/-- For `k.1 < -1`, `(nextUp k).1 = k.1 + 1`. -/
theorem nextUp_val_of_lt_negOne {k : IntNonzero} (hk : k.1 < -1) : (nextUp k).1 = k.1 + 1 := by
  rw [nextUp_val, ite_eq_right (by omega)]

/-- For negative `k`, `(nextDown k).1 = k.1 - 1`. -/
theorem nextDown_val_of_neg {k : IntNonzero} (hk : k.1 < 0) : (nextDown k).1 = k.1 - 1 := by
  rw [nextDown_val, ite_eq_right (by omega)]

/-- For `1 < k.1`, `(nextDown k).1 = k.1 - 1`. -/
theorem nextDown_val_of_gt_posOne {k : IntNonzero} (hk : 1 < k.1) : (nextDown k).1 = k.1 - 1 := by
  rw [nextDown_val, ite_eq_right (by omega)]

/-- `k ≠ nextUp k`. -/
@[simp] theorem ne_nextUp (k : IntNonzero) : k ≠ nextUp k := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [nextUp_val] at hv; split_ifs at hv <;> omega

/-- `nextUp k ≠ k`. -/
@[simp] theorem nextUp_ne (k : IntNonzero) : nextUp k ≠ k := (ne_nextUp k).symm

/-- `k ≠ nextDown k`. -/
@[simp] theorem ne_nextDown (k : IntNonzero) : k ≠ nextDown k := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [nextDown_val] at hv; split_ifs at hv <;> omega

/-- `nextDown k ≠ k`. -/
@[simp] theorem nextDown_ne (k : IntNonzero) : nextDown k ≠ k := (ne_nextDown k).symm

/-- `nextDown k ≠ nextUp k`. -/
@[simp] theorem nextDown_ne_nextUp (k : IntNonzero) : nextDown k ≠ nextUp k := fun h ↦ by
  have hv := congrArg Subtype.val h; rw [nextDown_val, nextUp_val] at hv
  have hk := k.2; split_ifs at hv <;> omega

/-- `nextUp k ≠ nextDown k`. -/
@[simp] theorem nextUp_ne_nextDown (k : IntNonzero) : nextUp k ≠ nextDown k :=
  (nextDown_ne_nextUp k).symm

end IntNonzero

/-! ### Section 2: Reduction from $\ell^1(\mathbb{Z})$ to $\ell^1(\mathbb{Z} \setminus \{0\})$ -/

section Reduction

private lemma lpOne_summable_abs {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    Summable fun i : ι ↦ |x i| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2

private lemma lpOne_summable {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) : Summable (⇑x) :=
  .of_norm (by simpa [Real.norm_eq_abs] using lpOne_summable_abs x)

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]; simp [Real.norm_eq_abs]

private def complZeroEquiv : IntNonzero ≃ ↑({(0 : ℤ)} : Set ℤ)ᶜ :=
  Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not.symm

private lemma summable_int_iff_intNonzero {f : ℤ → ℝ} :
    Summable f ↔ Summable fun k : IntNonzero ↦ f k.1 := by
  rw [← summable_subtype_and_compl (s := ({(0 : ℤ)} : Set ℤ))]
  have hc : (Summable fun x : ↑({(0 : ℤ)} : Set ℤ)ᶜ ↦ f x.1) ↔
      Summable fun k : IntNonzero ↦ f k.1 := complZeroEquiv.summable_iff.symm
  exact ⟨fun h ↦ hc.mp h.2, fun h ↦ ⟨(Set.finite_singleton (0 : ℤ)).summable _, hc.mpr h⟩⟩

private lemma tsum_int_eq_zero_add_intNonzero {f : ℤ → ℝ}
    (hf : Summable fun k : IntNonzero ↦ f k.1) :
    ∑' i : ℤ, f i = f 0 + ∑' k : IntNonzero, f k.1 := by
  have h0 : Summable (f ∘ (Subtype.val : ({(0 : ℤ)} : Set ℤ) → ℤ)) :=
    (Set.finite_singleton (0 : ℤ)).summable _
  have h := h0.tsum_add_tsum_compl (complZeroEquiv.summable_iff.mpr hf)
  rw [tsum_singleton, ← complZeroEquiv.tsum_eq] at h; exact h.symm

private lemma reducedVec_memℓp (p : lp (fun _ : ℤ ↦ ℝ) 1) :
    Memℓp (fun k : IntNonzero ↦ p k.1) 1 := by
  refine memℓp_gen ?_
  have hs : Summable fun k : IntNonzero ↦ |p k.1| :=
    (lpOne_summable_abs p).comp_injective Subtype.val_injective
  simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hs

private noncomputable def reducedVecLM :
    lp (fun _ : ℤ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 where
  toFun p := ⟨fun k : IntNonzero ↦ p k.1, reducedVec_memℓp p⟩
  map_add' _ _ := by ext k; simp only [lp.coeFn_add, Pi.add_apply]
  map_smul' _ _ := by
    ext k; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Restriction map $\mathbf{p} \mapsto \mathbf{z}$ from $\ell^1(\mathbb{Z})$ to
$\ell^1(\mathbb{Z} \setminus \{0\})$. -/
noncomputable def reducedVecCLM :
    lp (fun _ : ℤ ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  LinearMap.mkContinuous reducedVecLM 1 fun p ↦ by
    rw [one_mul, lpOne_norm_eq_tsum, lpOne_norm_eq_tsum]
    have hsum : Summable fun k : IntNonzero ↦ |p k.1| :=
      (lpOne_summable_abs p).comp_injective Subtype.val_injective
    rw [@tsum_int_eq_zero_add_intNonzero (fun i ↦ |p i|) hsum]
    exact le_add_of_nonneg_left (abs_nonneg _)

/-- Function-level unfolding of `reducedVecCLM`. -/
theorem reducedVecCLM_def (p : lp (fun _ : ℤ ↦ ℝ) 1) :
    ⇑(reducedVecCLM p) = fun k : IntNonzero ↦ p k.1 := by rfl

/-- Coordinate evaluation of `reducedVecCLM`. -/
@[simp, grind =]
theorem reducedVecCLM_apply (p : lp (fun _ : ℤ ↦ ℝ) 1) (k : IntNonzero) :
    reducedVecCLM p k = p k.1 := by rfl

/-- Operator norm bound `‖reducedVecCLM‖ ≤ 1`. -/
theorem norm_reducedVecCLM_le : ‖reducedVecCLM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `reducedVecCLM` annihilates basis vectors supported at `0`. -/
@[simp]
theorem reducedVecCLM_single_zero (c : ℝ) :
    reducedVecCLM (lp.single (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) c) = 0 := by
  ext k; rw [reducedVecCLM_apply, lp.coeFn_zero, Pi.zero_apply,
    lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) c k.2]

/-- `reducedVecCLM` maps `lp.single 1 k.1 c` on $\mathbb{Z}$ to `lp.single 1 k c`. -/
@[simp]
theorem reducedVecCLM_single_of_ne (k : IntNonzero) (c : ℝ) :
    reducedVecCLM (lp.single (E := fun _ : ℤ ↦ ℝ) 1 k.1 c) = lp.single 1 k c := by
  ext j
  rw [reducedVecCLM_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  simp only [Subtype.ext_iff]

private noncomputable def diffOfReducedVecFun (z : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : ℤ) :
    ℝ :=
  if h : i = 0 then -∑' k : IntNonzero, z k else z ⟨i, h⟩

private lemma diffOfReducedVec_memℓp (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    Memℓp (diffOfReducedVecFun z) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  rw [summable_int_iff_intNonzero]
  exact (lpOne_summable_abs z).congr fun k ↦ by rw [diffOfReducedVecFun, dite_eq_right k.2]

private lemma diffOfReducedVec_norm_le (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    ‖(⟨diffOfReducedVecFun z, diffOfReducedVec_memℓp z⟩ : lp (fun _ : ℤ ↦ ℝ) 1)‖ ≤
      2 * ‖z‖ := by
  let y : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨diffOfReducedVecFun z, diffOfReducedVec_memℓp z⟩
  have hy : ∀ i : ℤ, y i = diffOfReducedVecFun z i := fun _ ↦ rfl
  change ‖y‖ ≤ 2 * ‖z‖
  rw [lpOne_norm_eq_tsum, lpOne_norm_eq_tsum]; simp_rw [hy]
  have hsum : Summable fun k : IntNonzero ↦ |diffOfReducedVecFun z k.1| :=
    (lpOne_summable_abs z).congr fun k ↦ by rw [diffOfReducedVecFun, dite_eq_right k.2]
  rw [@tsum_int_eq_zero_add_intNonzero (fun i ↦ |diffOfReducedVecFun z i|) hsum]
  have hs : Summable fun k : IntNonzero ↦ ‖z k‖ := by
    simpa only [Real.norm_eq_abs] using lpOne_summable_abs z
  have hnorm : ‖∑' k : IntNonzero, z k‖ ≤ ∑' k : IntNonzero, ‖z k‖ := norm_tsum_le_tsum_norm hs
  have h0 : |diffOfReducedVecFun z 0| ≤ ∑' k : IntNonzero, |z k| := by
    rw [diffOfReducedVecFun, dite_eq_left rfl, abs_neg]; simpa only [Real.norm_eq_abs] using hnorm
  have hrest : ∑' k : IntNonzero, |diffOfReducedVecFun z k.1| = ∑' k : IntNonzero, |z k| :=
    tsum_congr fun k ↦ by rw [diffOfReducedVecFun, dite_eq_right k.2]
  rw [hrest]; linarith

private noncomputable def diffOfReducedVecLM :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 where
  toFun z := ⟨diffOfReducedVecFun z, diffOfReducedVec_memℓp z⟩
  map_add' z w := by
    ext i
    change diffOfReducedVecFun (z + w) i = diffOfReducedVecFun z i + diffOfReducedVecFun w i
    by_cases hi : i = 0
    · subst hi
      rw [diffOfReducedVecFun, dite_eq_left rfl, diffOfReducedVecFun, dite_eq_left rfl,
        diffOfReducedVecFun, dite_eq_left rfl]
      simp_rw [lp.coeFn_add, Pi.add_apply]
      rw [(lpOne_summable z).tsum_add (lpOne_summable w)]; ring
    · rw [diffOfReducedVecFun, dite_eq_right hi, diffOfReducedVecFun, dite_eq_right hi,
        diffOfReducedVecFun, dite_eq_right hi, lp.coeFn_add, Pi.add_apply]
  map_smul' c z := by
    ext i; change diffOfReducedVecFun (c • z) i = c * diffOfReducedVecFun z i
    by_cases hi : i = 0
    · subst hi
      rw [diffOfReducedVecFun, dite_eq_left rfl, diffOfReducedVecFun, dite_eq_left rfl]
      simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [tsum_mul_left]; ring
    · rw [diffOfReducedVecFun, dite_eq_right hi, diffOfReducedVecFun, dite_eq_right hi,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Zero-mass lift $\mathbf{z} \mapsto \mathbf{y}$ from $\ell^1(\mathbb{Z} \setminus \{0\})$
into $\ell^1(\mathbb{Z})$ setting $y_0 = -\sum_{k \neq 0} z_k$ and $y_k = z_k$ for $k \neq 0$. -/
noncomputable def diffOfReducedVecCLM :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 1 :=
  LinearMap.mkContinuous diffOfReducedVecLM 2 diffOfReducedVec_norm_le

/-- Coordinatewise definition of `diffOfReducedVecCLM`. -/
theorem diffOfReducedVecCLM_def (z : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : ℤ) :
    diffOfReducedVecCLM z i =
      if h : i = 0 then -∑' k : IntNonzero, z k else z ⟨i, h⟩ := by rfl

/-- `diffOfReducedVecCLM` at `0` equals `-∑' k : IntNonzero, z k`. -/
@[simp, grind =]
theorem diffOfReducedVecCLM_apply_zero (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    diffOfReducedVecCLM z 0 = -∑' k : IntNonzero, z k := by
  rw [diffOfReducedVecCLM_def, dite_eq_left rfl]

/-- `diffOfReducedVecCLM` at nonzero `i` equals `z ⟨i, hi⟩`. -/
@[simp, grind =]
theorem diffOfReducedVecCLM_apply_ne (z : lp (fun _ : IntNonzero ↦ ℝ) 1) {i : ℤ} (hi : i ≠ 0) :
    diffOfReducedVecCLM z i = z ⟨i, hi⟩ := by
  rw [diffOfReducedVecCLM_def, dite_eq_right hi]

/-- Operator norm bound `‖diffOfReducedVecCLM‖ ≤ 2`. -/
theorem norm_diffOfReducedVecCLM_le : ‖diffOfReducedVecCLM‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Total sum of `diffOfReducedVecCLM z` vanishes on $\mathbb{Z}$. -/
theorem lpOneSumCLM_diffOfReducedVecCLM (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    lpOneSumCLM ℤ (diffOfReducedVecCLM z) = 0 := by
  rw [lpOneSumCLM_apply, tsum_int_eq_zero_add_intNonzero
      ((lpOne_summable z).congr fun k ↦ by rw [diffOfReducedVecCLM_apply_ne _ k.2]),
    diffOfReducedVecCLM_apply_zero]
  simp_rw [fun k : IntNonzero ↦ diffOfReducedVecCLM_apply_ne z k.2]; ring

/-- `reducedVecCLM ∘L diffOfReducedVecCLM = 1`. -/
@[simp]
theorem reducedVecCLM_comp_diffOfReducedVecCLM :
    reducedVecCLM ∘L diffOfReducedVecCLM = 1 := by ext z k; simp [k.2]

/-- `reducedVecCLM (diffOfReducedVecCLM z) = z`. -/
@[simp]
theorem reducedVecCLM_diffOfReducedVecCLM (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    reducedVecCLM (diffOfReducedVecCLM z) = z := by ext k; simp [k.2]

/-- Action of `diffOfReducedVecCLM` on a standard basis vector `lp.single 1 j c`. -/
theorem diffOfReducedVecCLM_single (j : IntNonzero) (c : ℝ) :
    diffOfReducedVecCLM (lp.single 1 j c) =
      lp.single (E := fun _ : ℤ ↦ ℝ) 1 j.1 c - lp.single (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) c := by
  ext i; rw [lp.coeFn_sub, Pi.sub_apply]
  by_cases hi : i = 0
  · subst hi
    rw [diffOfReducedVecCLM_apply_zero, tsum_eq_single j (fun k hk ↦ by
      rw [lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 j c hk]),
      lp.single_apply_self, lp.single_apply, Pi.single_apply, ite_eq_right j.2.symm,
      lp.single_apply_self, zero_sub]
  · rw [diffOfReducedVecCLM_apply_ne _ hi, lp.single_apply, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply, Pi.single_apply, ite_eq_right hi, sub_zero]
    simp [Subtype.ext_iff]

/-- Affine unit-mass reconstruction $\mathbf{z} \mapsto \mathbf{p}$ on $\ell^1(\mathbb{Z})$,
setting $p_0 = 1 - \sum_{k \neq 0} z_k$ and $p_k = z_k$ for $k \neq 0$. -/
noncomputable def probOfReducedVec (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    lp (fun _ : ℤ ↦ ℝ) 1 :=
  diffOfReducedVecCLM z + lp.single 1 (0 : ℤ) 1

/-- Definitional unfolding of `probOfReducedVec`. -/
theorem probOfReducedVec_def (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    probOfReducedVec z = diffOfReducedVecCLM z + lp.single 1 (0 : ℤ) 1 := by rfl

/-- `probOfReducedVec z` at `0` equals `1 - ∑' k : IntNonzero, z k`. -/
@[simp, grind =]
theorem probOfReducedVec_apply_zero (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    probOfReducedVec z 0 = 1 - ∑' k : IntNonzero, z k := by
  rw [probOfReducedVec_def, lp.coeFn_add, Pi.add_apply, diffOfReducedVecCLM_apply_zero,
    lp.single_apply_self]; ring

/-- `probOfReducedVec z` at nonzero `i` equals `z ⟨i, hi⟩`. -/
@[simp, grind =]
theorem probOfReducedVec_apply_ne (z : lp (fun _ : IntNonzero ↦ ℝ) 1) {i : ℤ} (hi : i ≠ 0) :
    probOfReducedVec z i = z ⟨i, hi⟩ := by
  rw [probOfReducedVec_def, lp.coeFn_add, Pi.add_apply, diffOfReducedVecCLM_apply_ne _ hi,
    lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 hi, add_zero]

/-- `reducedVecCLM (probOfReducedVec z) = z`. -/
@[simp]
theorem reducedVecCLM_probOfReducedVec (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    reducedVecCLM (probOfReducedVec z) = z := by ext k; simp [k.2]

/-- Total mass of `probOfReducedVec z` equals `1`. -/
theorem lpOneSumCLM_probOfReducedVec (z : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    lpOneSumCLM ℤ (probOfReducedVec z) = 1 := by
  rw [probOfReducedVec_def, map_add, lpOneSumCLM_diffOfReducedVecCLM, zero_add,
    lpOneSumCLM_apply, tsum_eq_single (0 : ℤ)]
  · exact lp.single_apply_self (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1
  · intro i hi; exact lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (0 : ℤ) 1 hi

/-- Exact inversion `probOfReducedVec (reducedVecCLM p) = p` whenever `∑' i : ℤ, p i = 1`. -/
theorem probOfReducedVec_reducedVec {p : lp (fun _ : ℤ ↦ ℝ) 1} (hp : ∑' i : ℤ, p i = 1) :
    probOfReducedVec (reducedVecCLM p) = p := by
  ext i
  by_cases hi : i = 0
  · subst hi; rw [probOfReducedVec_apply_zero]
    have hsplit := tsum_int_eq_zero_add_intNonzero
      ((lpOne_summable p).comp_injective Subtype.val_injective)
    simp only [reducedVecCLM_apply]; linarith
  · rw [probOfReducedVec_apply_ne _ hi, reducedVecCLM_apply]

/-- For equal-mass vectors `p, q ∈ ℓ¹(ℤ)`, `p - q = diffOfReducedVecCLM (reducedVecCLM (p - q))`.
-/
theorem sub_eq_diffOfReducedVecCLM_reducedVec {p q : lp (fun _ : ℤ ↦ ℝ) 1}
    (hpq : ∑' i : ℤ, p i = ∑' i : ℤ, q i) :
    p - q = diffOfReducedVecCLM (reducedVecCLM (p - q)) := by
  ext i
  by_cases hi : i = 0
  · subst hi; rw [diffOfReducedVecCLM_apply_zero]
    have hsum_sub : ∑' j : ℤ, (p - q) j = 0 := by
      have heq : (fun j : ℤ ↦ (p - q) j) = fun j : ℤ ↦ p j - q j := by ext j; simp
      rw [heq, (lpOne_summable p).tsum_sub (lpOne_summable q), hpq, sub_self]
    have hsplit := tsum_int_eq_zero_add_intNonzero
      ((lpOne_summable (p - q)).comp_injective Subtype.val_injective)
    simp only [reducedVecCLM_apply]; linarith
  · rw [diffOfReducedVecCLM_apply_ne _ hi, reducedVecCLM_apply]

/-- **Reduced $\ell^1$-difference bound**: if `∑' i, p i = ∑' i, q i`, then
`‖p - q‖ ≤ 2 * ‖reducedVecCLM (p - q)‖`. -/
theorem norm_sub_le_two_norm_reducedVec {p q : lp (fun _ : ℤ ↦ ℝ) 1}
    (hpq : ∑' i : ℤ, p i = ∑' i : ℤ, q i) :
    ‖p - q‖ ≤ 2 * ‖reducedVecCLM (p - q)‖ := by
  conv_lhs => rw [sub_eq_diffOfReducedVecCLM_reducedVec hpq]
  exact (diffOfReducedVecCLM.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right norm_diffOfReducedVecCLM_le (norm_nonneg _))

end Reduction

/-! ### Section 3: Reduced operator $B(t)$ and forcing vector $\mathbf{f}(t)$ -/

section ReducedSystem

/-- Matrix entry `b_{ij}(t)` of the reduced operator $B(t)$ on `IntNonzero`. -/
def reducedEntry (P : BilateralBDP) (t : ℝ) (i j : IntNonzero) : ℝ :=
  generatorEntry P t i.1 j.1 -
    (if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0)

/-- Function-level unfolding of `reducedEntry`. -/
theorem reducedEntry_def (P : BilateralBDP) (t : ℝ) :
    reducedEntry P t = fun i j : IntNonzero ↦
      generatorEntry P t i.1 j.1 -
        (if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0) := by rfl

/-- Coordinate evaluation of `reducedEntry`. -/
@[simp, grind =]
theorem reducedEntry_apply (P : BilateralBDP) (t : ℝ) (i j : IntNonzero) :
    reducedEntry P t i j =
      generatorEntry P t i.1 j.1 -
        (if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0) := by rfl

/-- `reducedEntry P t i j = generatorEntry P t i.1 j.1 - generatorEntry P t i.1 0`. -/
theorem reducedEntry_eq_generatorEntry_sub (P : BilateralBDP) (t : ℝ) (i j : IntNonzero) :
    reducedEntry P t i j = generatorEntry P t i.1 j.1 - generatorEntry P t i.1 0 := by
  rw [reducedEntry_apply]; conv_rhs => arg 2; rw [generatorEntry_apply]
  rw [ite_eq_right (fun h ↦ absurd h i.2)]
  split_ifs <;> first | omega | ring

private lemma boundaryBias_summable_abs (P : BilateralBDP) (t : ℝ) :
    Summable fun i : IntNonzero ↦
      |if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0| := by
  refine summable_of_ne_finset_zero (s := ({negOne, posOne} : Finset IntNonzero)) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have hi1 : i.1 ≠ -1 := fun h ↦ hi.1 (Subtype.ext (h.trans negOne_val.symm))
  have hi2 : i.1 ≠ 1 := fun h ↦ hi.2 (Subtype.ext (h.trans posOne_val.symm))
  rw [ite_eq_right hi1, ite_eq_right hi2, abs_zero]

private lemma reducedEntry_summable_abs (P : BilateralBDP) (t : ℝ) (j : IntNonzero) :
    Summable fun i : IntNonzero ↦ |reducedEntry P t i j| :=
  (((generatorEntry_summable_abs P t j.1).comp_injective Subtype.val_injective).add
    (boundaryBias_summable_abs P t)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ by
    rw [reducedEntry_apply]; exact abs_sub _ _

private lemma tsum_abs_reducedEntry_le_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : IntNonzero) :
    ∑' i : IntNonzero, |reducedEntry P t i j| ≤ 6 * P.delta := by
  have h1 : Summable fun i : IntNonzero ↦ |generatorEntry P t i.1 j.1| :=
    (generatorEntry_summable_abs P t j.1).comp_injective Subtype.val_injective
  have h2 := boundaryBias_summable_abs P t
  have htri : ∑' i : IntNonzero, |reducedEntry P t i j| ≤
      (∑' i : IntNonzero, |generatorEntry P t i.1 j.1|) +
        ∑' i : IntNonzero, |if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0| := by
    rw [← h1.tsum_add h2]
    exact (reducedEntry_summable_abs P t j).tsum_le_tsum (fun i ↦ abs_sub _ _) (h1.add h2)
  have hbound1 : ∑' i : IntNonzero, |generatorEntry P t i.1 j.1| ≤ 4 * P.delta := by
    have hsplit := @tsum_int_eq_zero_add_intNonzero (fun i ↦ |generatorEntry P t i j.1|) h1
    linarith [tsum_abs_generatorEntry_le_of_nonneg P ht j.1,
      abs_nonneg (generatorEntry P t 0 j.1)]
  have hbound2 :
      ∑' i : IntNonzero, |if i.1 = -1 then P.mu t 0 else if i.1 = 1 then P.lam t 0 else 0| ≤
        2 * P.delta := by
    rw [tsum_eq_sum (s := ({negOne, posOne} : Finset IntNonzero)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hi1 : i.1 ≠ -1 := fun h ↦ hi.1 (Subtype.ext (h.trans negOne_val.symm))
      have hi2 : i.1 ≠ 1 := fun h ↦ hi.2 (Subtype.ext (h.trans posOne_val.symm))
      rw [ite_eq_right hi1, ite_eq_right hi2, abs_zero], Finset.sum_pair negOne_ne_posOne]
    simp only [negOne_val, ↓reduceIte, posOne_val, show (1 : ℤ) ≠ -1 by decide]
    rw [abs_of_nonneg (P.mu_nonneg ht 0), abs_of_nonneg (P.lam_nonneg ht 0)]
    linarith [P.mu_le_delta ht 0, P.lam_le_delta ht 0]
  linarith

/-- Reduced linear operator $B(t)$ on $\ell^1(\mathbb{Z} \setminus \{0\})$ obtained by
eliminating $p_0 = 1 - \sum_{k \neq 0} p_k$. -/
noncomputable def reducedOp (P : BilateralBDP) (t : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  reducedVecCLM ∘L generatorOp P t ∘L diffOfReducedVecCLM

/-- Definitional unfolding of `reducedOp`. -/
theorem reducedOp_def (P : BilateralBDP) (t : ℝ) :
    reducedOp P t = reducedVecCLM ∘L generatorOp P t ∘L diffOfReducedVecCLM := by rfl

/-- `reducedOp P t = 0` for `t < 0`. -/
@[simp]
theorem reducedOp_of_neg (P : BilateralBDP) {t : ℝ} (ht : t < 0) : reducedOp P t = 0 := by
  simp [reducedOp_def, generatorOp_of_neg P ht]

/-- Series action of `reducedOp P t` for `0 ≤ t`:
`(reducedOp P t z) i = ∑' j : IntNonzero, reducedEntry P t i j * z j`. -/
theorem reducedOp_apply (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (z : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    reducedOp P t z i = ∑' j : IntNonzero, reducedEntry P t i j * z j := by
  rw [reducedOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    reducedVecCLM_apply, generatorOp_apply_eq_tsum_of_nonneg P ht]
  have hsum1 : Summable fun j : IntNonzero ↦ generatorEntry P t i.1 j.1 * z j := by
    refine summable_of_ne_finset_zero
      (s := ({i, nextDown i, nextUp i} : Finset IntNonzero)) fun j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h0 : i.1 ≠ j.1 := fun h ↦ hj.1 (Subtype.ext h.symm)
    have h1 : i.1 ≠ j.1 + 1 := fun h ↦ hj.2.1 (Subtype.ext (by
      rw [nextDown_val]; have := i.2; have := j.2; split_ifs <;> omega))
    have h2 : i.1 ≠ j.1 - 1 := fun h ↦ hj.2.2 (Subtype.ext (by
      rw [nextUp_val]; have := i.2; have := j.2; split_ifs <;> omega))
    rw [generatorEntry_eq_zero_of_ne P t h0 h1 h2, zero_mul]
  have hsum2 : Summable fun j : IntNonzero ↦ -(generatorEntry P t i.1 0 * z j) :=
    ((lpOne_summable z).mul_left (generatorEntry P t i.1 0)).neg
  rw [@tsum_int_eq_zero_add_intNonzero
    (fun k ↦ generatorEntry P t i.1 k * diffOfReducedVecCLM z k)
    (hsum1.congr fun j ↦ by rw [diffOfReducedVecCLM_apply_ne _ j.2]),
    diffOfReducedVecCLM_apply_zero]
  simp_rw [fun j : IntNonzero ↦ diffOfReducedVecCLM_apply_ne z j.2]
  have hconst : generatorEntry P t i.1 0 * -∑' j : IntNonzero, z j =
      ∑' j : IntNonzero, -(generatorEntry P t i.1 0 * z j) := by
    rw [mul_neg, ← tsum_mul_left, ← tsum_neg]
  rw [hconst, ← hsum2.tsum_add hsum1]
  exact tsum_congr fun j ↦ by rw [reducedEntry_eq_generatorEntry_sub]; ring

/-- Action of `reducedOp P t` on a single-coordinate vector for `0 ≤ t`. -/
theorem reducedOp_single (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : IntNonzero) (c : ℝ) (i : IntNonzero) :
    reducedOp P t (lp.single 1 j c) i = c * reducedEntry P t i j := by
  rw [reducedOp_apply P ht, tsum_eq_single j]
  · simp [mul_comm]
  · intro k hk; rw [lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 j c hk, mul_zero]

/-- Uniform operator norm bound `‖reducedOp P t‖ ≤ 6 * P.delta` for `0 ≤ t`. -/
theorem norm_reducedOp_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖reducedOp P t‖ ≤ 6 * P.delta := by
  refine (reducedOp P t).lpOne_opNorm_le (mul_nonneg (by norm_num) P.delta_nonneg) fun j ↦ ?_
  rw [lpOne_norm_eq_tsum, show (fun i : IntNonzero ↦ |reducedOp P t (lp.single 1 j 1) i|) =
    fun i : IntNonzero ↦ |reducedEntry P t i j| from
      funext fun i ↦ by rw [reducedOp_single P ht j 1 i, one_mul]]
  exact tsum_abs_reducedEntry_le_of_nonneg P ht j

/-- Strong integrability of `reducedOp P` on `[a, b]` (`0 ≤ a ≤ b`) with weight `6 * P.delta`.
-/
theorem isStronglyIntegrableLinearOn_reducedOp (P : BilateralBDP) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsStronglyIntegrableLinearOn (reducedOp P) a b (fun _ ↦ 6 * P.delta) := by
  refine isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable hab
    (integrableOn_const (C := 6 * P.delta) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) P.delta_nonneg) ?_ fun j ↦ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_reducedOp_le P (ha.trans ht.1)
  · exact reducedVecCLM.continuous.comp_aestronglyMeasurable
      ((isStronglyIntegrableLinearOn_generatorOp P ha hab).aestronglyMeasurable_apply
        (diffOfReducedVecCLM (lp.single 1 j 1)))

/-- Forcing vector $\mathbf{f}(t) = \mu_0(t) e_{-1} + \lambda_0(t) e_1$ in the reduced system
`\eqref{216}` for `0 ≤ t` (extended by `0` for `t < 0`). -/
noncomputable def forcingVec (P : BilateralBDP) (t : ℝ) : lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if 0 ≤ t then
    P.mu t 0 • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1
  else 0

/-- Definitional unfolding of `forcingVec`. -/
theorem forcingVec_def (P : BilateralBDP) (t : ℝ) :
    forcingVec P t = if 0 ≤ t then
      P.mu t 0 • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1
    else 0 := by rfl

/-- `forcingVec P t = 0` for `t < 0`. -/
@[simp]
theorem forcingVec_of_neg (P : BilateralBDP) {t : ℝ} (ht : t < 0) : forcingVec P t = 0 := by
  rw [forcingVec_def, ite_eq_right (not_le.mpr ht)]

/-- Explicit formula for `forcingVec P t` when `0 ≤ t`. -/
theorem forcingVec_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    forcingVec P t = P.mu t 0 • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1 := by
  rw [forcingVec_def, ite_eq_left ht]

/-- `reducedVecCLM (generatorOp P t (lp.single 1 0 1)) = forcingVec P t` for all `t : ℝ`. -/
theorem reducedVecCLM_generatorOp_single_zero (P : BilateralBDP) (t : ℝ) :
    reducedVecCLM (generatorOp P t (lp.single 1 (0 : ℤ) 1)) = forcingVec P t := by
  by_cases ht : 0 ≤ t
  · rw [generatorOp_single_one_eq_of_nonneg P ht 0, map_add, map_add, map_smul, map_smul,
      map_smul, reducedVecCLM_single_zero, smul_zero, zero_add,
      show (0 : ℤ) + 1 = posOne.1 by rfl, show (0 : ℤ) - 1 = negOne.1 by rfl,
      reducedVecCLM_single_of_ne posOne 1, reducedVecCLM_single_of_ne negOne 1,
      forcingVec_of_nonneg P ht, add_comm]
  · have hlt : t < 0 := not_le.mp ht
    rw [generatorOp_of_neg P hlt, zero_apply, map_zero, forcingVec_of_neg P hlt]

/-- Norm bound `‖forcingVec P t‖ ≤ 2 * P.delta` for `0 ≤ t`. -/
theorem norm_forcingVec_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖forcingVec P t‖ ≤ 2 * P.delta := by
  rw [forcingVec_of_nonneg P ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (P.mu_nonneg ht 0), abs_of_nonneg (P.lam_nonneg ht 0),
    lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, norm_one, mul_one, mul_one]
  linarith [P.mu_le_delta ht 0, P.lam_le_delta ht 0]

/-- `forcingVec P` is Bochner integrable on every `[a, b]` with `0 ≤ a ≤ b`. -/
theorem integrableOn_forcingVec (P : BilateralBDP) {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) :
    IntegrableOn (forcingVec P) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hmeas : AEStronglyMeasurable (forcingVec P) (volume.restrict (Icc a b)) :=
    ((((P.aestronglyMeasurable_mu 0).mono_set hsub).smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1)).add
      (((P.aestronglyMeasurable_lam 0).mono_set hsub).smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (forcingVec_of_nonneg P (ha.trans ht.1)).symm)
  refine (integrableOn_const (C := 2 * P.delta) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_forcingVec_le P (ha.trans ht.1)

private lemma intervalIntegrable_generatorOp_of_continuousOn (P : BilateralBDP) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc a b) {p : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hp_cont : ContinuousOn p (Icc a b)) :
    ∀ r ∈ Icc a b, IntervalIntegrable (fun τ ↦ generatorOp P τ (p τ)) volume s r := by
  have hp_on := (isStronglyIntegrableLinearOn_generatorOp P ha hab).isCaratheodoryLipschitzOn
    |>.integrableOn_comp hp_cont
  intro r hr
  rcases le_total s r with hsr | hrs
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hsr).mpr
      (hp_on.mono_set (Icc_subset_Icc hs.1 hr.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hrs).mpr
      (hp_on.mono_set (Icc_subset_Icc hr.1 hs.2))).symm

private lemma uIoc_subset_Icc {a b s r : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b)
    {τ : ℝ} (hτ : τ ∈ uIoc s r) : τ ∈ Icc a b := by
  rcases le_total s r with hsr | hrs
  · rw [uIoc_of_le hsr] at hτ; exact ⟨hs.1.trans hτ.1.le, hτ.2.trans hr.2⟩
  · rw [uIoc_comm, uIoc_of_le hrs] at hτ; exact ⟨hr.1.trans hτ.1.le, hτ.2.trans hs.2⟩

private lemma lpOneSumCLM_eq_of_eq_add_intervalIntegral (P : BilateralBDP) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc a b) {p : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_int : ∀ r ∈ Icc a b, p r = p s + ∫ τ in s..r, generatorOp P τ (p τ)) :
    ∀ τ ∈ Icc a b, ∑' i : ℤ, p τ i = ∑' i : ℤ, p s i := fun τ hτ ↦ by
  have hiv := intervalIntegrable_generatorOp_of_continuousOn P ha hab hs hp_cont τ hτ
  have heq := congrArg (lpOneSumCLM ℤ) (hp_int τ hτ)
  rw [map_add, ← (lpOneSumCLM ℤ).intervalIntegral_comp_comm hiv] at heq
  have hzero : (∫ u in s..τ, lpOneSumCLM ℤ (generatorOp P u (p u))) = 0 := by
    rw [← intervalIntegral.integral_zero (a := s) (b := τ)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    exact lpOneSumCLM_generatorOp P (ha.trans (uIoc_subset_Icc hs hτ hu).1) _
  rw [hzero, add_zero] at heq
  simpa only [lpOneSumCLM_apply] using heq

/-- **Inhomogeneous reduced equation `\eqref{216}`**: if `p` solves the forward integral
equation on `[a, b]` (`0 ≤ a ≤ b`) and `∑' i, p s i = 1`, then `z r := reducedVecCLM (p r)`
satisfies `z r = z s + ∫ τ in s..r, (reducedOp P τ (z τ) + forcingVec P τ)`. -/
theorem reducedVec_eq_add_intervalIntegral (P : BilateralBDP) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc a b)
    {p : ℝ → lp (fun _ : ℤ ↦ ℝ) 1} (hp_cont : ContinuousOn p (Icc a b))
    (hp_int : ∀ r ∈ Icc a b, p r = p s + ∫ τ in s..r, generatorOp P τ (p τ))
    (hp_sum : ∑' i : ℤ, p s i = 1) :
    ∀ r ∈ Icc a b, reducedVecCLM (p r) =
      reducedVecCLM (p s) +
        ∫ τ in s..r, (reducedOp P τ (reducedVecCLM (p τ)) + forcingVec P τ) := by
  have hiv := intervalIntegrable_generatorOp_of_continuousOn P ha hab hs hp_cont
  have hmass := lpOneSumCLM_eq_of_eq_add_intervalIntegral P ha hab hs hp_cont hp_int
  intro r hr
  have hred := congrArg reducedVecCLM (hp_int r hr)
  rw [map_add, ← reducedVecCLM.intervalIntegral_comp_comm (hiv r hr)] at hred
  refine hred.trans (congrArg (reducedVecCLM (p s) + ·) ?_)
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  have hp_rec : p τ = diffOfReducedVecCLM (reducedVecCLM (p τ)) + lp.single 1 (0 : ℤ) 1 := by
    rw [← probOfReducedVec_def,
      probOfReducedVec_reducedVec ((hmass τ (uIoc_subset_Icc hs hr hτ)).trans hp_sum)]
  conv_lhs => rw [hp_rec, map_add, map_add, reducedVecCLM_generatorOp_single_zero]
  rfl

/-- **Homogeneous reduced difference equation `\eqref{216n}`**: for two solutions `p₁, p₂`
with equal mass `∑' i, p₁ s i = ∑' i, p₂ s i`, `y r := reducedVecCLM (p₁ r - p₂ r)` satisfies
`y r = y s + ∫ τ in s..r, reducedOp P τ (y τ)`. -/
theorem reducedVec_sub_eq_add_intervalIntegral (P : BilateralBDP) {a b s : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hs : s ∈ Icc a b)
    {p₁ p₂ : ℝ → lp (fun _ : ℤ ↦ ℝ) 1}
    (hp₁_cont : ContinuousOn p₁ (Icc a b)) (hp₂_cont : ContinuousOn p₂ (Icc a b))
    (hp₁_int : ∀ r ∈ Icc a b, p₁ r = p₁ s + ∫ τ in s..r, generatorOp P τ (p₁ τ))
    (hp₂_int : ∀ r ∈ Icc a b, p₂ r = p₂ s + ∫ τ in s..r, generatorOp P τ (p₂ τ))
    (hp_sum : ∑' i : ℤ, p₁ s i = ∑' i : ℤ, p₂ s i) :
    ∀ r ∈ Icc a b, reducedVecCLM (p₁ r - p₂ r) =
      reducedVecCLM (p₁ s - p₂ s) + ∫ τ in s..r, reducedOp P τ (reducedVecCLM (p₁ τ - p₂ τ)) := by
  let q : ℝ → lp (fun _ : ℤ ↦ ℝ) 1 := fun τ ↦ p₁ τ - p₂ τ
  have hq_cont : ContinuousOn q (Icc a b) := hp₁_cont.sub hp₂_cont
  have hiv₁ := intervalIntegrable_generatorOp_of_continuousOn P ha hab hs hp₁_cont
  have hiv₂ := intervalIntegrable_generatorOp_of_continuousOn P ha hab hs hp₂_cont
  have hivq := intervalIntegrable_generatorOp_of_continuousOn P ha hab hs hq_cont
  have hq_int : ∀ r ∈ Icc a b, q r = q s + ∫ τ in s..r, generatorOp P τ (q τ) := fun r hr ↦ by
    dsimp only [q]; rw [hp₁_int r hr, hp₂_int r hr]
    have hsub_int : (∫ τ in s..r, generatorOp P τ (p₁ τ)) -
        (∫ τ in s..r, generatorOp P τ (p₂ τ)) = ∫ τ in s..r, generatorOp P τ (q τ) := by
      rw [← intervalIntegral.integral_sub (hiv₁ r hr) (hiv₂ r hr)]
      exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ _ ↦ by rw [map_sub])
    rw [← hsub_int]; abel
  have hmass_q := lpOneSumCLM_eq_of_eq_add_intervalIntegral P ha hab hs hq_cont hq_int
  have htsum : ∀ τ, ∑' i : ℤ, q τ i = ∑' i : ℤ, p₁ τ i - ∑' i : ℤ, p₂ τ i := fun τ ↦ by
    rw [show (fun i : ℤ ↦ q τ i) = fun i : ℤ ↦ p₁ τ i - p₂ τ i from funext fun i ↦ by simp [q],
      (lpOne_summable (p₁ τ)).tsum_sub (lpOne_summable (p₂ τ))]
  intro r hr
  have hred := congrArg reducedVecCLM (hq_int r hr)
  rw [map_add, ← reducedVecCLM.intervalIntegral_comp_comm (hivq r hr)] at hred
  refine hred.trans (congrArg (reducedVecCLM (q s) + ·) ?_)
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  have hmp : ∑' i : ℤ, p₁ τ i = ∑' i : ℤ, p₂ τ i := by
    have hqt := hmass_q τ (uIoc_subset_Icc hs hr hτ)
    rw [htsum, htsum, hp_sum, sub_self, sub_eq_zero] at hqt; exact hqt
  have hq_rec : q τ = diffOfReducedVecCLM (reducedVecCLM (q τ)) :=
    sub_eq_diffOfReducedVecCLM_reducedVec hmp
  conv_lhs => rw [hq_rec]
  rfl

end ReducedSystem

/-! ### Section 4: Semicirculant $D^*$ (`tailSumEntry`) and inverse $(D^*)^{-1}$ -/

section Semicirculant

/-- Matrix entry of the inverse semicirculant operator $(D^*)^{-1}$ on `IntNonzero`. -/
def semicirculantInvEntry (i j : IntNonzero) : ℝ :=
  if 1 ≤ i.1 then (if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0)
  else (if j.1 = i.1 then -1 else if j.1 = i.1 - 1 then 1 else 0)

/-- Function-level unfolding of `semicirculantInvEntry`. -/
theorem semicirculantInvEntry_def :
    semicirculantInvEntry = fun i j : IntNonzero ↦
      if 1 ≤ i.1 then (if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0)
      else (if j.1 = i.1 then -1 else if j.1 = i.1 - 1 then 1 else 0) := by rfl

/-- Coordinate evaluation of `semicirculantInvEntry`. -/
@[simp, grind =]
theorem semicirculantInvEntry_apply (i j : IntNonzero) :
    semicirculantInvEntry i j =
      if 1 ≤ i.1 then (if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0)
      else (if j.1 = i.1 then -1 else if j.1 = i.1 - 1 then 1 else 0) := by rfl

/-- Every column of `semicirculantInvEntry` is absolutely summable. -/
theorem semicirculantInvEntry_summable_abs (j : IntNonzero) :
    Summable fun i : IntNonzero ↦ |semicirculantInvEntry i j| := by
  refine summable_of_ne_finset_zero
    (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have hij : j.1 ≠ i.1 := fun h ↦ hi.1 (Subtype.ext h.symm)
  have hid : j.1 ≠ i.1 + 1 := fun h ↦ hi.2.1 (Subtype.ext (by
    rw [nextDown_val]; have := i.2; have := j.2; split_ifs <;> omega))
  have hiu : j.1 ≠ i.1 - 1 := fun h ↦ hi.2.2 (Subtype.ext (by
    rw [nextUp_val]; have := i.2; have := j.2; split_ifs <;> omega))
  rw [semicirculantInvEntry_apply]
  split_ifs <;> exact abs_zero

/-- Every column $\ell^1$-norm of `semicirculantInvEntry` is at most `2`. -/
theorem tsum_abs_semicirculantInvEntry_le (j : IntNonzero) :
    ∑' i : IntNonzero, |semicirculantInvEntry i j| ≤ 2 := by
  have hj := j.2
  have hle1 : ∀ a b : IntNonzero, |semicirculantInvEntry a b| ≤ 1 := fun a b ↦ by
    rw [semicirculantInvEntry_apply]; split_ifs <;> norm_num
  by_cases hjpos : 1 ≤ j.1
  · rw [tsum_eq_sum (s := ({j, nextDown j} : Finset IntNonzero)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hij : j.1 ≠ i.1 := fun h ↦ hi.1 (Subtype.ext h.symm)
      have hid : j.1 ≠ i.1 + 1 := fun h ↦ hi.2 (Subtype.ext (by
        rw [nextDown_val]; have := i.2; split_ifs <;> omega))
      rw [semicirculantInvEntry_apply]
      split_ifs <;> first | omega | exact abs_zero]
    rw [Finset.sum_pair (ne_nextDown j)]
    linarith [hle1 j j, hle1 (nextDown j) j]
  · rw [tsum_eq_sum (s := ({j, nextUp j} : Finset IntNonzero)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hij : j.1 ≠ i.1 := fun h ↦ hi.1 (Subtype.ext h.symm)
      have hiu : j.1 ≠ i.1 - 1 := fun h ↦ hi.2 (Subtype.ext (by
        rw [nextUp_val]; have := i.2; split_ifs <;> omega))
      rw [semicirculantInvEntry_apply]
      split_ifs <;> first | omega | exact abs_zero]
    rw [Finset.sum_pair (ne_nextUp j)]
    linarith [hle1 j j, hle1 (nextUp j) j]

/-- Inverse semicirculant operator $(D^*)^{-1}$ on $\ell^1(\mathbb{Z} \setminus \{0\})$. -/
noncomputable def semicirculantInvOp :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  SequenceSpace.lpOneMatrixCLM semicirculantInvEntry
    semicirculantInvEntry_summable_abs ⟨2, by norm_num, tsum_abs_semicirculantInvEntry_le⟩

/-- Definitional unfolding of `semicirculantInvOp`. -/
theorem semicirculantInvOp_def :
    semicirculantInvOp = SequenceSpace.lpOneMatrixCLM semicirculantInvEntry
      semicirculantInvEntry_summable_abs ⟨2, by norm_num, tsum_abs_semicirculantInvEntry_le⟩ := by
  rfl

/-- Series action of `semicirculantInvOp`. -/
theorem semicirculantInvOp_apply_eq_tsum (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    semicirculantInvOp u i = ∑' j : IntNonzero, semicirculantInvEntry i j * u j := by
  rw [semicirculantInvOp_def, SequenceSpace.lpOneMatrixCLM_apply]

/-- Explicit coordinate formula for `(D^*)^{-1} u`:
`u i - u (nextUp i)` for `1 ≤ i.1`, and `-u i + u (nextDown i)` for `i.1 ≤ -1`. -/
@[simp]
theorem semicirculantInvOp_apply (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    semicirculantInvOp u i =
      if 1 ≤ i.1 then u i - u (nextUp i) else -u i + u (nextDown i) := by
  rw [semicirculantInvOp_apply_eq_tsum]
  have hi := i.2
  by_cases hip : 1 ≤ i.1
  · rw [ite_eq_left hip]
    have hnu : (nextUp i).1 = i.1 + 1 := nextUp_val_of_pos (by omega)
    rw [tsum_eq_sum (s := ({i, nextUp i} : Finset IntNonzero)) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.1 ≠ i.1 := fun h ↦ hj.1 (Subtype.ext h)
      have h2 : j.1 ≠ i.1 + 1 := fun h ↦ hj.2 (Subtype.ext (by rw [hnu, h]))
      rw [semicirculantInvEntry_apply, ite_eq_left hip, ite_eq_right h1, ite_eq_right h2,
        zero_mul]]
    rw [Finset.sum_pair (ne_nextUp i), semicirculantInvEntry_apply, semicirculantInvEntry_apply,
      ite_eq_left hip, ite_eq_left hip, ite_eq_left rfl, ite_eq_right (by rw [hnu]; omega),
      ite_eq_left hnu]
    ring
  · rw [ite_eq_right hip]
    have hnd : (nextDown i).1 = i.1 - 1 := nextDown_val_of_neg (by omega)
    rw [tsum_eq_sum (s := ({i, nextDown i} : Finset IntNonzero)) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.1 ≠ i.1 := fun h ↦ hj.1 (Subtype.ext h)
      have h2 : j.1 ≠ i.1 - 1 := fun h ↦ hj.2 (Subtype.ext (by rw [hnd, h]))
      rw [semicirculantInvEntry_apply, ite_eq_right hip, ite_eq_right h1, ite_eq_right h2,
        zero_mul]]
    rw [Finset.sum_pair (ne_nextDown i), semicirculantInvEntry_apply, semicirculantInvEntry_apply,
      ite_eq_right hip, ite_eq_right hip, ite_eq_left rfl, ite_eq_right (by rw [hnd]; omega),
      ite_eq_left hnd]
    ring

/-- `(D^*)^{-1} e_1 = e_1`. -/
@[simp]
theorem semicirculantInvOp_single_posOne :
    semicirculantInvOp (lp.single 1 posOne 1) = lp.single 1 posOne 1 := by
  ext i; rw [semicirculantInvOp_apply]
  simp only [lp.single_apply, Pi.single_apply, Subtype.ext_iff, posOne_val, nextUp_val,
    nextDown_val]
  have hi := i.2; split_ifs <;> first | omega | ring

/-- `(D^*)^{-1} e_j = e_j - e_{j-1}` for `1 < j.1`. -/
theorem semicirculantInvOp_single_gt_one {j : IntNonzero} (hj : 1 < j.1) :
    semicirculantInvOp (lp.single 1 j 1) = lp.single 1 j 1 - lp.single 1 (nextDown j) 1 := by
  ext i; rw [semicirculantInvOp_apply, lp.coeFn_sub, Pi.sub_apply]
  simp only [lp.single_apply, Pi.single_apply, Subtype.ext_iff, nextUp_val, nextDown_val]
  have hi := i.2; split_ifs <;> first | omega | ring

/-- `(D^*)^{-1} e_{-1} = -e_{-1}`. -/
@[simp]
theorem semicirculantInvOp_single_negOne :
    semicirculantInvOp (lp.single 1 negOne 1) = -lp.single 1 negOne 1 := by
  ext i; rw [semicirculantInvOp_apply, lp.coeFn_neg, Pi.neg_apply]
  simp only [lp.single_apply, Pi.single_apply, Subtype.ext_iff, negOne_val, nextUp_val,
    nextDown_val]
  have hi := i.2; split_ifs <;> first | omega | ring

/-- `(D^*)^{-1} e_j = e_{j+1} - e_j` for `j.1 < -1`. -/
theorem semicirculantInvOp_single_lt_negOne {j : IntNonzero} (hj : j.1 < -1) :
    semicirculantInvOp (lp.single 1 j 1) = lp.single 1 (nextUp j) 1 - lp.single 1 j 1 := by
  ext i; rw [semicirculantInvOp_apply, lp.coeFn_sub, Pi.sub_apply]
  simp only [lp.single_apply, Pi.single_apply, Subtype.ext_iff, nextUp_val, nextDown_val]
  have hi := i.2; split_ifs <;> first | omega | ring

/-- Operator norm bound `‖semicirculantInvOp‖ ≤ 2`. -/
theorem norm_semicirculantInvOp_le : ‖semicirculantInvOp‖ ≤ 2 := by
  rw [semicirculantInvOp_def]
  exact SequenceSpace.norm_lpOneMatrixCLM_le _ _ _ (by norm_num) tsum_abs_semicirculantInvEntry_le

/-- Exact operator norm `‖semicirculantInvOp‖ = 2`. -/
theorem norm_semicirculantInvOp_eq : ‖semicirculantInvOp‖ = 2 := by
  refine le_antisymm norm_semicirculantInvOp_le ?_
  let j₂ : IntNonzero := ⟨2, by decide⟩
  have hcol : ‖semicirculantInvOp (lp.single 1 j₂ 1)‖ = 2 := by
    rw [semicirculantInvOp_single_gt_one (by decide : 1 < j₂.1), lpOne_norm_eq_tsum]
    simp_rw [lp.coeFn_sub, Pi.sub_apply]
    rw [tsum_eq_sum (s := ({j₂, nextDown j₂} : Finset IntNonzero)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 j₂ 1 hi.1,
        lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 (nextDown j₂) 1 hi.2,
        sub_zero, abs_zero]]
    rw [Finset.sum_pair (ne_nextDown j₂), lp.single_apply_self, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 (nextDown j₂) 1 (ne_nextDown j₂),
      lp.single_apply_ne (E := fun _ : IntNonzero ↦ ℝ) 1 j₂ 1 (ne_nextDown j₂).symm]
    norm_num
  have hle := semicirculantInvOp.le_opNorm (lp.single 1 j₂ 1)
  rwa [hcol, lp.norm_single zero_lt_one, norm_one, mul_one] at hle

/-- **Sharp $\ell^1(\mathbb{Z})$ difference bound via $(D^*)^{-1}$**:
`‖diffOfReducedVecCLM (semicirculantInvOp u)‖ ≤ 2 * ‖u‖` for all `u`. -/
theorem norm_diffOfReducedVec_semicirculantInvOp_le (u : lp (fun _ : IntNonzero ↦ ℝ) 1) :
    ‖diffOfReducedVecCLM (semicirculantInvOp u)‖ ≤ 2 * ‖u‖ := by
  have hcomp : ‖diffOfReducedVecCLM ∘L semicirculantInvOp‖ ≤ 2 := by
    refine (diffOfReducedVecCLM ∘L semicirculantInvOp).lpOne_opNorm_le (by norm_num) fun j ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    have h12 : ∀ a b : ℤ, ‖lp.single (E := fun _ : ℤ ↦ ℝ) 1 a 1 - lp.single 1 b 1‖ ≤ 2 :=
      fun a b ↦ (norm_sub_le _ _).trans (by
        rw [lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, norm_one]; norm_num)
    rcases lt_or_gt_of_ne j.2 with hjneg | hjpos
    · rcases eq_or_lt_of_le (show j.1 ≤ -1 by omega) with hj1 | hjlt
      · rw [show j = negOne from Subtype.ext hj1, semicirculantInvOp_single_negOne, map_neg,
          norm_neg, diffOfReducedVecCLM_single]; exact h12 _ _
      · rw [semicirculantInvOp_single_lt_negOne hjlt, map_sub, diffOfReducedVecCLM_single,
          diffOfReducedVecCLM_single, sub_sub_sub_cancel_right]; exact h12 _ _
    · rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hjgt
      · rw [show j = posOne from Subtype.ext hj1.symm, semicirculantInvOp_single_posOne,
          diffOfReducedVecCLM_single]; exact h12 _ _
      · rw [semicirculantInvOp_single_gt_one hjgt, map_sub, diffOfReducedVecCLM_single,
          diffOfReducedVecCLM_single, sub_sub_sub_cancel_right]; exact h12 _ _
  exact ((diffOfReducedVecCLM ∘L semicirculantInvOp).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hcomp (norm_nonneg u))

/-- Pointwise semicirculant operator $D^*$ acting by tail sums:
`(D^* z)_k = ∑_{n=0}^\infty z_{k+n}` for `k ≥ 1` and `-∑_{n=0}^\infty z_{k-n}` for `k ≤ -1`. -/
noncomputable def tailSumEntry (z : IntNonzero → ℝ) (k : IntNonzero) : ℝ :=
  if h : 1 ≤ k.1 then ∑' n : ℕ, z ⟨k.1 + n, by omega⟩
  else -∑' n : ℕ, z ⟨k.1 - n, by have hk := k.2; omega⟩

/-- Definitional unfolding of `tailSumEntry`. -/
theorem tailSumEntry_def (z : IntNonzero → ℝ) (k : IntNonzero) :
    tailSumEntry z k =
      if h : 1 ≤ k.1 then ∑' n : ℕ, z ⟨k.1 + n, by omega⟩
      else -∑' n : ℕ, z ⟨k.1 - n, by have hk := k.2; omega⟩ := by rfl

/-- `tailSumEntry` for positive `k : IntNonzero`. -/
theorem tailSumEntry_of_pos (z : IntNonzero → ℝ) {k : IntNonzero} (hk : 1 ≤ k.1) :
    tailSumEntry z k = ∑' n : ℕ, z ⟨k.1 + n, by omega⟩ := by
  rw [tailSumEntry_def, dite_eq_left hk]

/-- `tailSumEntry` for negative `k : IntNonzero`. -/
theorem tailSumEntry_of_neg (z : IntNonzero → ℝ) {k : IntNonzero} (hk : k.1 < 0) :
    tailSumEntry z k = -∑' n : ℕ, z ⟨k.1 - n, by omega⟩ := by
  rw [tailSumEntry_def, dite_eq_right (by omega : ¬ (1 ≤ k.1))]

private lemma posShift_inj {a : ℤ} (ha : 1 ≤ a) :
    Function.Injective (fun n : ℕ ↦ (⟨a + n, by omega⟩ : IntNonzero)) := fun _ _ h ↦ by
  have hv := congrArg Subtype.val h; dsimp at hv; omega

private lemma negShift_inj {a : ℤ} (ha : a < 0) :
    Function.Injective (fun n : ℕ ↦ (⟨a - n, by omega⟩ : IntNonzero)) := fun _ _ h ↦ by
  have hv := congrArg Subtype.val h; dsimp at hv; omega

/-- Right-inverse identity `D^* ((D^*)^{-1} u) = u` for every `u ∈ ℓ¹(ℤ \ {0})`. -/
theorem tailSumEntry_semicirculantInvOp (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (k : IntNonzero) :
    tailSumEntry (semicirculantInvOp u) k = u k := by
  have hk := k.2
  by_cases hpos : 1 ≤ k.1
  · rw [tailSumEntry_of_pos _ hpos]
    let f : ℕ → IntNonzero := fun n ↦ ⟨k.1 + n, by omega⟩
    have hf_inj : Function.Injective f := posShift_inj hpos
    have hterm : ∀ n, semicirculantInvOp u (f n) = u (f n) - u (f (n + 1)) := fun n ↦ by
      rw [semicirculantInvOp_apply, ite_eq_left (by dsimp [f]; omega)]
      have hnu : nextUp (f n) = f (n + 1) := by
        ext; rw [nextUp_val_of_pos (by dsimp [f]; omega)]; dsimp [f]; ring
      rw [hnu]
    have hpart : ∀ N, ∑ n ∈ Finset.range N, semicirculantInvOp u (f n) = u k - u (f N) :=
      fun N ↦ by
        simp_rw [hterm]; rw [Finset.sum_range_sub' (fun n ↦ u (f n)) N]
        rw [show f 0 = k from Subtype.ext (by simp [f])]
    have htend : Tendsto (fun N ↦ u (f N)) atTop (𝓝 0) :=
      ((lpOne_summable u).comp_injective hf_inj).tendsto_atTop_zero
    have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, semicirculantInvOp u (f n))
        atTop (𝓝 (u k)) := by
      simp_rw [hpart]; simpa only [sub_zero] using tendsto_const_nhds.sub htend
    have hsum : Summable fun n : ℕ ↦ semicirculantInvOp u (f n) :=
      (lpOne_summable (semicirculantInvOp u)).comp_injective hf_inj
    exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim2
  · rw [tailSumEntry_of_neg _ (by omega)]
    let f : ℕ → IntNonzero := fun n ↦ ⟨k.1 - n, by omega⟩
    have hf_inj : Function.Injective f := negShift_inj (by omega)
    have hterm : ∀ n, semicirculantInvOp u (f n) = -(u (f n) - u (f (n + 1))) := fun n ↦ by
      rw [semicirculantInvOp_apply, ite_eq_right (by dsimp [f]; omega)]
      have hnd : nextDown (f n) = f (n + 1) := by
        ext; rw [nextDown_val_of_neg (by dsimp [f]; omega)]; dsimp [f]; ring
      rw [hnd]; ring
    have hpart : ∀ N, ∑ n ∈ Finset.range N, semicirculantInvOp u (f n) = -(u k - u (f N)) :=
      fun N ↦ by
        simp_rw [hterm, Finset.sum_neg_distrib]; rw [Finset.sum_range_sub' (fun n ↦ u (f n)) N]
        rw [show f 0 = k from Subtype.ext (by simp [f])]
    have htend : Tendsto (fun N ↦ u (f N)) atTop (𝓝 0) :=
      ((lpOne_summable u).comp_injective hf_inj).tendsto_atTop_zero
    have hlim2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, semicirculantInvOp u (f n))
        atTop (𝓝 (-u k)) := by
      simp_rw [hpart]; simpa only [sub_zero] using (tendsto_const_nhds.sub htend).neg
    have hsum : Summable fun n : ℕ ↦ semicirculantInvOp u (f n) :=
      (lpOne_summable (semicirculantInvOp u)).comp_injective hf_inj
    have hres := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim2
    change -∑' n : ℕ, semicirculantInvOp u (f n) = u k
    rw [hres, neg_neg]

/-- Left-inverse uniqueness identity: if `u k = tailSumEntry z k` for all `k` with
`z, u ∈ ℓ¹(ℤ \ {0})`, then `z = semicirculantInvOp u`. -/
theorem eq_semicirculantInvOp_of_eq_tailSumEntry
    {z u : lp (fun _ : IntNonzero ↦ ℝ) 1} (h : ∀ k : IntNonzero, u k = tailSumEntry z k) :
    z = semicirculantInvOp u := by
  ext i; rw [semicirculantInvOp_apply]; have hi := i.2
  by_cases hpos : 1 ≤ i.1
  · rw [ite_eq_left hpos, h i, h (nextUp i), tailSumEntry_of_pos _ hpos,
      tailSumEntry_of_pos _ (by rw [nextUp_val_of_pos (by omega)]; omega)]
    let f : ℕ → IntNonzero := fun n ↦ ⟨i.1 + n, by omega⟩
    have hsum : Summable fun n : ℕ ↦ z (f n) :=
      (lpOne_summable z).comp_injective (posShift_inj hpos)
    have hsplit : ∑' n : ℕ, z (f n) = z (f 0) + ∑' n : ℕ, z (f (n + 1)) := hsum.tsum_eq_zero_add
    rw [show f 0 = i from Subtype.ext (by simp [f])] at hsplit
    have hshift : (∑' n : ℕ, z ⟨(nextUp i).1 + n, by
        rw [nextUp_val_of_pos (by omega)]; omega⟩) = ∑' n : ℕ, z (f (n + 1)) := by
      refine tsum_congr fun n ↦ congrArg z (Subtype.ext ?_)
      dsimp [f]; rw [nextUp_val_of_pos (by omega)]; ring
    rw [hshift, show (∑' n : ℕ, z ⟨i.1 + n, by omega⟩) = ∑' n : ℕ, z (f n) from rfl, hsplit]
    ring
  · rw [ite_eq_right hpos, h i, h (nextDown i), tailSumEntry_of_neg _ (by omega),
      tailSumEntry_of_neg _ (by rw [nextDown_val_of_neg (by omega)]; omega)]
    let f : ℕ → IntNonzero := fun n ↦ ⟨i.1 - n, by omega⟩
    have hsum : Summable fun n : ℕ ↦ z (f n) :=
      (lpOne_summable z).comp_injective (negShift_inj (by omega : i.1 < 0))
    have hsplit : ∑' n : ℕ, z (f n) = z (f 0) + ∑' n : ℕ, z (f (n + 1)) := hsum.tsum_eq_zero_add
    rw [show f 0 = i from Subtype.ext (by simp [f])] at hsplit
    have hshift : (∑' n : ℕ, z ⟨(nextDown i).1 - n, by
        rw [nextDown_val_of_neg (by omega)]; omega⟩) = ∑' n : ℕ, z (f (n + 1)) := by
      refine tsum_congr fun n ↦ congrArg z (Subtype.ext ?_)
      dsimp [f]; rw [nextDown_val_of_neg (by omega)]; ring
    rw [hshift, show (∑' n : ℕ, z ⟨i.1 - n, by omega⟩) = ∑' n : ℕ, z (f n) from rfl, hsplit]
    ring

/-- `semicirculantInvOp` is injective. -/
theorem semicirculantInvOp_injective : Function.Injective semicirculantInvOp := fun u₁ u₂ hu ↦ by
  ext k; rw [← tailSumEntry_semicirculantInvOp u₁ k, hu, tailSumEntry_semicirculantInvOp u₂ k]

/-- **Erratum check (`srzk_2021_10_15.tex:622`)**: the power series of $D^*_L$ is
$P_L(z) = -\sum_{i=0}^\infty z^i$ and of $D^*_U$ is $P_U(z) = \sum_{i=0}^\infty z^i$, so the
Cauchy product $P_L(z) P_U(z)$ equals $-\sum_{n=0}^\infty (n + 1) z^n$ (with a minus sign),
whose reciprocal is $-1 + 2z - z^2$ (whereas the positive series $\sum (n + 1) z^n$ cited in the
source yields $-1$ instead of $1$ when multiplied by $-1 + 2z - z^2$). -/
theorem semicirculant_power_series_sign_erratum :
    let a : ℕ → ℝ := fun _ ↦ -1
    let b : ℕ → ℝ := fun _ ↦ 1
    let c : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)
    let r : ℕ → ℝ := fun n ↦ if n = 0 then -1 else if n = 1 then 2 else if n = 2 then -1 else 0
    (∀ n : ℕ, c n = -((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), c k * r (n - k) = if n = 0 then 1 else 0) ∧
      (∑ k ∈ Finset.range 1, ((k : ℝ) + 1) * r (0 - k) = -1) := by
  intro a b c r
  have hc : ∀ n : ℕ, c n = -((n : ℝ) + 1) := fun n ↦ by simp [c, a, b]
  refine ⟨hc, fun n ↦ ?_, by norm_num [r]⟩
  simp_rw [hc]
  rcases n with _ | _ | _ | m
  · norm_num [r]
  · simp [Finset.sum_range_succ, r]; ring
  · simp [Finset.sum_range_succ, r]; ring
  · rw [ite_eq_right (by omega),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : (∑ k ∈ Finset.range (m + 1), (-((k : ℝ) + 1)) * r (m + 3 - k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [r, show m + 3 - k ≠ 0 by omega, show m + 3 - k ≠ 1 by omega,
          show m + 3 - k ≠ 2 by omega]
    rw [hzero, zero_add]
    simp only [r, show m + 3 - (m + 3) = 0 by omega, show m + 3 - (m + 2) = 1 by omega,
      show m + 3 - (m + 1) = 2 by omega, ↓reduceIte]
    push_cast; ring

end Semicirculant

/-! ### Section 5: Transformed operator $B^*(t)$ and similarity intertwining -/

section TransformedOperator

/-- Matrix entry of the transformed operator $B^*(t) = D^* B(t) (D^*)^{-1}$ on `IntNonzero`.
-/
def transformedEntry (P : BilateralBDP) (t : ℝ) (i j : IntNonzero) : ℝ :=
  if j.1 < 0 then
    if i = j then -(P.lam t j.1 + P.mu t (j.1 + 1))
    else if i = nextDown j then P.mu t j.1
    else if i = nextUp j then P.lam t (j.1 + 1)
    else 0
  else
    if i = j then -(P.lam t (j.1 - 1) + P.mu t j.1)
    else if i = nextDown j then P.mu t (j.1 - 1)
    else if i = nextUp j then P.lam t j.1
    else 0

/-- Function-level unfolding of `transformedEntry`. -/
theorem transformedEntry_def (P : BilateralBDP) (t : ℝ) :
    transformedEntry P t = fun i j : IntNonzero ↦
      if j.1 < 0 then
        if i = j then -(P.lam t j.1 + P.mu t (j.1 + 1))
        else if i = nextDown j then P.mu t j.1
        else if i = nextUp j then P.lam t (j.1 + 1)
        else 0
      else
        if i = j then -(P.lam t (j.1 - 1) + P.mu t j.1)
        else if i = nextDown j then P.mu t (j.1 - 1)
        else if i = nextUp j then P.lam t j.1
        else 0 := by rfl

/-- Coordinate evaluation of `transformedEntry`. -/
@[simp, grind =]
theorem transformedEntry_apply (P : BilateralBDP) (t : ℝ) (i j : IntNonzero) :
    transformedEntry P t i j =
      if j.1 < 0 then
        if i = j then -(P.lam t j.1 + P.mu t (j.1 + 1))
        else if i = nextDown j then P.mu t j.1
        else if i = nextUp j then P.lam t (j.1 + 1)
        else 0
      else
        if i = j then -(P.lam t (j.1 - 1) + P.mu t j.1)
        else if i = nextDown j then P.mu t (j.1 - 1)
        else if i = nextUp j then P.lam t j.1
        else 0 := by rfl

/-- **Metzler property**: all off-diagonal entries of $B^*(t)$ are nonnegative for `0 ≤ t`. -/
theorem transformedEntry_nonneg_of_ne (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    {i j : IntNonzero} (hij : i ≠ j) : 0 ≤ transformedEntry P t i j := by
  rw [transformedEntry_apply]
  by_cases hj : j.1 < 0 <;> [rw [ite_eq_left hj]; rw [ite_eq_right hj]] <;>
    rw [ite_eq_right hij] <;> split_ifs <;>
    first | exact P.mu_nonneg ht _ | exact P.lam_nonneg ht _ | exact le_rfl

/-- Every column of `transformedEntry P t` is absolutely summable. -/
theorem transformedEntry_summable_abs (P : BilateralBDP) (t : ℝ) (j : IntNonzero) :
    Summable fun i : IntNonzero ↦ |transformedEntry P t i j| := by
  refine summable_of_ne_finset_zero
    (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  rw [transformedEntry_apply]; simp [hi.1, hi.2.1, hi.2.2]

/-- Every column $\ell^1$-norm of `transformedEntry P t` is at most `4 * P.delta` for `0 ≤ t`. -/
theorem tsum_abs_transformedEntry_le_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : IntNonzero) :
    ∑' i : IntNonzero, |transformedEntry P t i j| ≤ 4 * P.delta := by
  rw [tsum_eq_sum (s := ({j, nextDown j, nextUp j} : Finset IntNonzero)) fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [transformedEntry_apply]; simp [hi.1, hi.2.1, hi.2.2]]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    transformedEntry_apply, transformedEntry_apply, transformedEntry_apply]
  by_cases hj : j.1 < 0 <;>
    simp only [hj, ↓reduceIte, nextDown_ne, nextUp_ne, nextUp_ne_nextDown]
  · rw [abs_neg, abs_of_nonneg (add_nonneg (P.lam_nonneg ht _) (P.mu_nonneg ht _)),
      abs_of_nonneg (P.mu_nonneg ht _), abs_of_nonneg (P.lam_nonneg ht _)]
    linarith [P.lam_le_delta ht j.1, P.mu_le_delta ht (j.1 + 1),
      P.mu_le_delta ht j.1, P.lam_le_delta ht (j.1 + 1)]
  · rw [abs_neg, abs_of_nonneg (add_nonneg (P.lam_nonneg ht _) (P.mu_nonneg ht _)),
      abs_of_nonneg (P.mu_nonneg ht _), abs_of_nonneg (P.lam_nonneg ht _)]
    linarith [P.lam_le_delta ht (j.1 - 1), P.mu_le_delta ht j.1,
      P.mu_le_delta ht (j.1 - 1), P.lam_le_delta ht j.1]

/-- Transformed operator $B^*(t) = D^* B(t) (D^*)^{-1}$ on $\ell^1(\mathbb{Z} \setminus \{0\})$
for `0 ≤ t` (extended by `0` for `t < 0`). -/
noncomputable def transformedOp (P : BilateralBDP) (t : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 →L[ℝ] lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if ht : 0 ≤ t then
    SequenceSpace.lpOneMatrixCLM (transformedEntry P t)
      (transformedEntry_summable_abs P t)
      ⟨4 * P.delta, mul_nonneg (by norm_num) P.delta_nonneg,
        fun j ↦ tsum_abs_transformedEntry_le_of_nonneg P ht j⟩
  else 0

/-- Coordinatewise definitional unfolding of `transformedOp`. -/
theorem transformedOp_def (P : BilateralBDP) (t : ℝ) (u : lp (fun _ : IntNonzero ↦ ℝ) 1)
    (i : IntNonzero) :
    transformedOp P t u i =
      if 0 ≤ t then ∑' j : IntNonzero, transformedEntry P t i j * u j else 0 := by
  by_cases ht : 0 ≤ t <;> simp [transformedOp, ht, SequenceSpace.lpOneMatrixCLM_apply]

/-- `transformedOp P t = 0` for `t < 0`. -/
@[simp]
theorem transformedOp_of_neg (P : BilateralBDP) {t : ℝ} (ht : t < 0) : transformedOp P t = 0 := by
  simp [transformedOp, not_le.mpr ht]

/-- Series action of `transformedOp P t` for `0 ≤ t`. -/
theorem transformedOp_apply_eq_tsum_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (u : lp (fun _ : IntNonzero ↦ ℝ) 1) (i : IntNonzero) :
    transformedOp P t u i = ∑' j : IntNonzero, transformedEntry P t i j * u j := by
  rw [transformedOp_def, ite_eq_left ht]

/-- Action of `transformedOp P t` on a single-coordinate vector for `0 ≤ t`. -/
theorem transformedOp_single (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : IntNonzero) (c : ℝ) (i : IntNonzero) :
    transformedOp P t (lp.single 1 j c) i = c * transformedEntry P t i j := by
  simp only [transformedOp, ht, ↓reduceDIte]
  exact SequenceSpace.lpOneMatrixCLM_single _ _ _ j c i

/-- Vector formula for `transformedOp P t (lp.single 1 j 1)` when `0 ≤ t`. -/
theorem transformedOp_single_one_eq_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t)
    (j : IntNonzero) :
    transformedOp P t (lp.single 1 j 1) =
      if j.1 < 0 then
        (-(P.lam t j.1 + P.mu t (j.1 + 1))) • lp.single 1 j 1 +
          P.mu t j.1 • lp.single 1 (nextDown j) 1 +
          P.lam t (j.1 + 1) • lp.single 1 (nextUp j) 1
      else
        (-(P.lam t (j.1 - 1) + P.mu t j.1)) • lp.single 1 j 1 +
          P.mu t (j.1 - 1) • lp.single 1 (nextDown j) 1 +
          P.lam t j.1 • lp.single 1 (nextUp j) 1 := by
  ext i
  rw [transformedOp_single P ht j 1 i, one_mul, transformedEntry_apply]
  by_cases hj : j.1 < 0 <;>
    simp only [hj, ↓reduceIte, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  all_goals
    rcases eq_or_ne i j with rfl | hij
    · simp [ne_nextDown, ne_nextUp]
    · rcases eq_or_ne i (nextDown j) with rfl | hid
      · simp [hij, nextDown_ne_nextUp j]
      · rcases eq_or_ne i (nextUp j) with rfl | hiu <;> simp [*]

/-- Uniform operator-norm bound `‖transformedOp P t‖ ≤ 4 * P.delta` for `0 ≤ t`. -/
theorem norm_transformedOp_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖transformedOp P t‖ ≤ 4 * P.delta := by
  simp only [transformedOp, ht, ↓reduceDIte]
  exact SequenceSpace.norm_lpOneMatrixCLM_le _ _ _
    (mul_nonneg (by norm_num) P.delta_nonneg) (tsum_abs_transformedEntry_le_of_nonneg P ht)

/-- Strong integrability of `transformedOp P` on `[a, b]` (`0 ≤ a ≤ b`) with weight `4 * P.delta`.
-/
theorem isStronglyIntegrableLinearOn_transformedOp (P : BilateralBDP) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsStronglyIntegrableLinearOn (transformedOp P) a b (fun _ ↦ 4 * P.delta) := by
  refine isStronglyIntegrableLinearOn_of_single_aestronglyMeasurable hab
    (integrableOn_const (C := 4 * P.delta) (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg (by norm_num) P.delta_nonneg) ?_ fun j ↦ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_transformedOp_le P (ha.trans ht.1)
  · have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
    let e : IntNonzero → lp (fun _ : IntNonzero ↦ ℝ) 1 := fun k ↦ lp.single 1 k 1
    by_cases hj : j.1 < 0
    · refine (((((P.aestronglyMeasurable_lam j.1).mono_set hsub).add
          ((P.aestronglyMeasurable_mu (j.1 + 1)).mono_set hsub)).neg.smul_const (e j)).add
        (((P.aestronglyMeasurable_mu j.1).mono_set hsub).smul_const (e (nextDown j)))).add
        (((P.aestronglyMeasurable_lam (j.1 + 1)).mono_set hsub).smul_const
          (e (nextUp j))) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Pi.add_apply, Pi.neg_apply, e]
      rw [transformedOp_single_one_eq_of_nonneg P (ha.trans ht.1) j, ite_eq_left hj]
    · refine (((((P.aestronglyMeasurable_lam (j.1 - 1)).mono_set hsub).add
          ((P.aestronglyMeasurable_mu j.1).mono_set hsub)).neg.smul_const (e j)).add
        (((P.aestronglyMeasurable_mu (j.1 - 1)).mono_set hsub).smul_const
          (e (nextDown j)))).add
        (((P.aestronglyMeasurable_lam j.1).mono_set hsub).smul_const (e (nextUp j))) |>.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [Pi.add_apply, Pi.neg_apply, e]
      rw [transformedOp_single_one_eq_of_nonneg P (ha.trans ht.1) j, ite_eq_right hj]

private lemma reducedOp_single_eq (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) (k : IntNonzero) :
    reducedOp P t (lp.single 1 k 1) =
      (-(P.lam t k.1 + P.mu t k.1)) • lp.single 1 k 1 +
        P.lam t k.1 • reducedVecCLM (lp.single 1 (k.1 + 1) 1) +
        P.mu t k.1 • reducedVecCLM (lp.single 1 (k.1 - 1) 1) - forcingVec P t := by
  rw [reducedOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    diffOfReducedVecCLM_single, map_sub, map_sub,
    reducedVecCLM_generatorOp_single_zero, generatorOp_single_one_eq_of_nonneg P ht k.1,
    map_add, map_add, map_smul, map_smul, map_smul, reducedVecCLM_single_of_ne]

/-- **Semicirculant intertwining identity**: `(D^*)^{-1} ∘ B^*(t) = B(t) ∘ (D^*)^{-1}` for
`0 ≤ t`. -/
theorem semicirculantInvOp_comp_transformedOp (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    semicirculantInvOp ∘L transformedOp P t = reducedOp P t ∘L semicirculantInvOp := by
  refine lpOne_clm_ext_single fun j ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    transformedOp_single_one_eq_of_nonneg P ht j]
  rcases lt_or_gt_of_ne j.2 with hjneg | hjpos
  · rw [ite_eq_left hjneg, map_add, map_add, map_smul, map_smul, map_smul]
    rcases eq_or_lt_of_le (show j.1 ≤ -1 by omega) with hj1 | hjlt
    · have : j = negOne := Subtype.ext hj1; subst this
      have hnd_lt : (nextDown negOne).1 < -1 := by
        rw [nextDown_val_of_neg (by decide), negOne_val]; decide
      rw [semicirculantInvOp_single_negOne, map_neg, reducedOp_single_eq P ht negOne,
        semicirculantInvOp_single_lt_negOne hnd_lt, nextUp_negOne, nextUp_nextDown,
        semicirculantInvOp_single_posOne, forcingVec_of_nonneg P ht, negOne_val,
        show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) - 1 = (nextDown negOne).1 by rfl,
        reducedVecCLM_single_zero, reducedVecCLM_single_of_ne]
      simp only [smul_neg, smul_sub, smul_zero, add_zero]; module
    · have hnd_lt : (nextDown j).1 < -1 := by rw [nextDown_val_of_neg hjneg]; omega
      rw [semicirculantInvOp_single_lt_negOne hjlt, map_sub,
        semicirculantInvOp_single_lt_negOne hnd_lt, nextUp_nextDown]
      rcases eq_or_lt_of_le (show j.1 ≤ -2 by omega) with hj2 | hjlt2
      · have hjnu : nextUp j = negOne :=
          Subtype.ext (by rw [nextUp_val_of_lt_negOne hjlt, negOne_val]; omega)
        rw [hjnu, semicirculantInvOp_single_negOne, reducedOp_single_eq P ht negOne,
          reducedOp_single_eq P ht j, negOne_val,
          show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) - 1 = j.1 by omega,
          show j.1 + 1 = negOne.1 by rw [negOne_val]; omega,
          show j.1 - 1 = (nextDown j).1 by rw [nextDown_val_of_neg hjneg],
          reducedVecCLM_single_zero, reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne,
          reducedVecCLM_single_of_ne]
        simp only [smul_neg, smul_sub, smul_zero, add_zero, negOne_val]; module
      · have hnu_lt : (nextUp j).1 < -1 := by rw [nextUp_val_of_lt_negOne hjlt]; omega
        rw [semicirculantInvOp_single_lt_negOne hnu_lt,
          reducedOp_single_eq P ht (nextUp j), reducedOp_single_eq P ht j,
          nextUp_val_of_lt_negOne hjlt,
          show j.1 + 1 + 1 = (nextUp (nextUp j)).1 by
            rw [nextUp_val_of_lt_negOne hnu_lt, nextUp_val_of_lt_negOne hjlt],
          show j.1 + 1 - 1 = j.1 by ring,
          show j.1 + 1 = (nextUp j).1 by rw [nextUp_val_of_lt_negOne hjlt],
          show j.1 - 1 = (nextDown j).1 by rw [nextDown_val_of_neg hjneg],
          reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne,
          reducedVecCLM_single_of_ne]
        simp only [smul_sub]; module
  · rw [ite_eq_right (not_lt.mpr hjpos.le), map_add, map_add, map_smul, map_smul, map_smul]
    rcases eq_or_lt_of_le (show 1 ≤ j.1 by omega) with hj1 | hjgt
    · have : j = posOne := Subtype.ext hj1.symm; subst this
      have hnu_gt : 1 < (nextUp posOne).1 := by
        rw [nextUp_val_of_pos (by decide), posOne_val]; decide
      rw [semicirculantInvOp_single_posOne, reducedOp_single_eq P ht posOne,
        semicirculantInvOp_single_gt_one hnu_gt, nextDown_posOne, nextDown_nextUp,
        semicirculantInvOp_single_negOne, forcingVec_of_nonneg P ht, posOne_val,
        show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = (nextUp posOne).1 by rfl,
        reducedVecCLM_single_zero, reducedVecCLM_single_of_ne]
      simp only [smul_neg, smul_sub, smul_zero, add_zero]; module
    · have hnu_gt : 1 < (nextUp j).1 := by rw [nextUp_val_of_pos hjpos]; omega
      rw [semicirculantInvOp_single_gt_one hjgt, map_sub,
        semicirculantInvOp_single_gt_one hnu_gt, nextDown_nextUp]
      rcases eq_or_lt_of_le (show 2 ≤ j.1 by omega) with hj2 | hjgt2
      · have hjnd : nextDown j = posOne :=
          Subtype.ext (by rw [nextDown_val_of_gt_posOne hjgt, posOne_val]; omega)
        rw [hjnd, semicirculantInvOp_single_posOne, reducedOp_single_eq P ht j,
          reducedOp_single_eq P ht posOne, posOne_val,
          show (1 : ℤ) - 1 = 0 by decide, show (1 : ℤ) + 1 = j.1 by omega,
          show j.1 - 1 = posOne.1 by rw [posOne_val]; omega,
          show j.1 + 1 = (nextUp j).1 by rw [nextUp_val_of_pos hjpos],
          reducedVecCLM_single_zero, reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne,
          reducedVecCLM_single_of_ne]
        simp only [smul_sub, smul_zero, add_zero, posOne_val]; module
      · have hnd_gt : 1 < (nextDown j).1 := by rw [nextDown_val_of_gt_posOne hjgt]; omega
        rw [semicirculantInvOp_single_gt_one hnd_gt,
          reducedOp_single_eq P ht j, reducedOp_single_eq P ht (nextDown j),
          nextDown_val_of_gt_posOne hjgt,
          show j.1 - 1 - 1 = (nextDown (nextDown j)).1 by
            rw [nextDown_val_of_gt_posOne hnd_gt, nextDown_val_of_gt_posOne hjgt],
          show j.1 - 1 + 1 = j.1 by ring,
          show j.1 - 1 = (nextDown j).1 by rw [nextDown_val_of_gt_posOne hjgt],
          show j.1 + 1 = (nextUp j).1 by rw [nextUp_val_of_pos hjpos],
          reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne, reducedVecCLM_single_of_ne,
          reducedVecCLM_single_of_ne]
        simp only [smul_sub]; module

/-- Transformed forcing vector $D^* \mathbf{f}(t) = -\mu_0(t) e_{-1} + \lambda_0(t) e_1$ for
`0 ≤ t` (extended by `0` for `t < 0`). -/
noncomputable def transformedForcingVec (P : BilateralBDP) (t : ℝ) :
    lp (fun _ : IntNonzero ↦ ℝ) 1 :=
  if 0 ≤ t then
    -(P.mu t 0) • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1
  else 0

/-- Definitional unfolding of `transformedForcingVec`. -/
theorem transformedForcingVec_def (P : BilateralBDP) (t : ℝ) :
    transformedForcingVec P t = if 0 ≤ t then
      -(P.mu t 0) • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1
    else 0 := by rfl

/-- `transformedForcingVec P t = 0` for `t < 0`. -/
@[simp]
theorem transformedForcingVec_of_neg (P : BilateralBDP) {t : ℝ} (ht : t < 0) :
    transformedForcingVec P t = 0 := by
  rw [transformedForcingVec_def, ite_eq_right (not_le.mpr ht)]

/-- Explicit formula for `transformedForcingVec P t` when `0 ≤ t`. -/
theorem transformedForcingVec_of_nonneg (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    transformedForcingVec P t =
      -(P.mu t 0) • lp.single 1 negOne 1 + P.lam t 0 • lp.single 1 posOne 1 := by
  rw [transformedForcingVec_def, ite_eq_left ht]

/-- `(D^*)^{-1} (D^* f(t)) = f(t)` for all `t : ℝ`. -/
@[simp]
theorem semicirculantInvOp_transformedForcingVec (P : BilateralBDP) (t : ℝ) :
    semicirculantInvOp (transformedForcingVec P t) = forcingVec P t := by
  by_cases ht : 0 ≤ t
  · rw [transformedForcingVec_of_nonneg P ht, forcingVec_of_nonneg P ht, map_add, map_smul,
      map_smul, semicirculantInvOp_single_negOne, semicirculantInvOp_single_posOne,
      smul_neg, neg_smul, neg_neg]
  · have hlt : t < 0 := not_le.mp ht
    rw [transformedForcingVec_of_neg P hlt, forcingVec_of_neg P hlt, map_zero]

/-- Norm bound `‖transformedForcingVec P t‖ ≤ 2 * P.delta` for `0 ≤ t`. -/
theorem norm_transformedForcingVec_le (P : BilateralBDP) {t : ℝ} (ht : 0 ≤ t) :
    ‖transformedForcingVec P t‖ ≤ 2 * P.delta := by
  rw [transformedForcingVec_of_nonneg P ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (P.mu_nonneg ht 0), abs_of_nonneg (P.lam_nonneg ht 0),
    lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, norm_one, mul_one, mul_one]
  linarith [P.mu_le_delta ht 0, P.lam_le_delta ht 0]

/-- `transformedForcingVec P` is Bochner integrable on every `[a, b]` with `0 ≤ a ≤ b`. -/
theorem integrableOn_transformedForcingVec (P : BilateralBDP) {a b : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) :
    IntegrableOn (transformedForcingVec P) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht ↦ ha.trans ht.1
  have hmeas : AEStronglyMeasurable (transformedForcingVec P) (volume.restrict (Icc a b)) :=
    ((((P.aestronglyMeasurable_mu 0).mono_set hsub).neg.smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 negOne 1)).add
      (((P.aestronglyMeasurable_lam 0).mono_set hsub).smul_const
        (lp.single (E := fun _ : IntNonzero ↦ ℝ) 1 posOne 1))).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (transformedForcingVec_of_nonneg P (ha.trans ht.1)).symm)
  refine (integrableOn_const (C := 2 * P.delta) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact norm_transformedForcingVec_le P (ha.trans ht.1)

end TransformedOperator

end Papers.arxiv_2110_02191
