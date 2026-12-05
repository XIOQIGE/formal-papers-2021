module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2111_13745.PermutationAndBijection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Topological Conjugacy of Functions Going Up and Down and Chebyshev Polynomials

This module formalizes continuous maps on closed intervals going up and down $p$ times, the
transfer of Frobenius-equivariant finite-field bijections along topological conjugacies with the
sawtooth map $g_p$, the specialization to Chebyshev polynomials $T_p$ of the first kind on
$[-1, 1]$ via the conjugacy $h(x) = \cos(\pi x)$, and the explicit root factorization of
$T_{p^n}(X) - X$ (`arXiv:2111.13745v3`, `ff2023.tex`, §5). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.13745».GoesUpAndDown`: predicate that a map `f : Set.Icc u v → Set.Icc u v`
  goes up and down `p` times, instantiated on `sawtooth p` (`sawtooth_goesUpAndDown`),
  transferred along continuous bijective conjugacies (`GoesUpAndDown.of_semiconj`,
  `goesUpAndDown_of_semiconj`), and instantiated on `chebMap p` (`chebMap_goesUpAndDown`).
* `Papers.«arxiv-2111.13745».homeomorphOfContinuousBijective`,
  `Papers.«arxiv-2111.13745».strictMono_or_strictAnti_of_continuous_bijective`: homeomorphism and
  strict monotonicity/antitonicity of continuous bijections `[0, 1] → [u, v]`.
* `Papers.«arxiv-2111.13745».fixedPointsEquivOfSemiconj`,
  `Papers.«arxiv-2111.13745».bijConjugate`, `Papers.«arxiv-2111.13745».bijConjugate_pow_eq`,
  `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_of_semiconj`,
  `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_galoisField_of_semiconj`: explicit and
  existential Frobenius-equivariant bijections $\mathrm{FP}(f^n) \simeq \mathbb{F}_{p^n}$ for maps
  conjugate to $g_p$.
* `Papers.«arxiv-2111.13745».chebyshev_T_recurrence`,
  `Papers.«arxiv-2111.13745».chebyshev_T_small_examples`,
  `Papers.«arxiv-2111.13745».chebyshev_T_eval_cos`,
  `Papers.«arxiv-2111.13745».chebyshev_T_comp`,
  `Papers.«arxiv-2111.13745».chebyshev_T_comp_iterate`: recurrence, degree-$2..6$ examples, cosine
  characterization, and composition/iteration identities for $T_n \in \mathbb{R}[X]$.
* `Papers.«arxiv-2111.13745».chebMap`, `Papers.«arxiv-2111.13745».cosPiMap`,
  `Papers.«arxiv-2111.13745».semiconj_cosPiMap_sawtooth_chebMap`,
  `Papers.«arxiv-2111.13745».bijChebyshev`, `Papers.«arxiv-2111.13745».bijChebyshev_pow_eq`,
  `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_chebMap`,
  `Papers.«arxiv-2111.13745».exists_equiv_fixedPoints_chebMap_galoisField`: restricted Chebyshev
  self-map on $[-1, 1]$, conjugacy $T_p \circ \cos(\pi \cdot) = \cos(\pi g_p(\cdot))$, and induced
  finite-field bijections.
* `Papers.«arxiv-2111.13745».fixedPoints_chebMap_iterate_eq_range`,
  `Papers.«arxiv-2111.13745».chebyshev_T_pow_eq_X_add_prod`,
  `Papers.«arxiv-2111.13745».chebyshev_T_pow_eq_X_add_even_odd_prod`,
  `Papers.«arxiv-2111.13745».chebyshev_T_two_pow_eq_X_add_prod`: enumeration of fixed points of
  $T_p^n$ on $[-1, 1]$ and repaired polynomial factorizations of $T_{p^n}(X) - X$.

## Source correspondence

* `ff2023.tex`, §5, Definition 5.1: `GoesUpAndDown`, `sawtooth_goesUpAndDown`,
  `GoesUpAndDown.of_semiconj`, `goesUpAndDown_of_semiconj`.
* `ff2023.tex`, §5, Theorem 5.2: `homeomorphOfContinuousBijective`,
  `strictMono_or_strictAnti_of_continuous_bijective`, `fixedPointsEquivOfSemiconj`,
  `bijConjugate`, `bijConjugate_pow_eq`, `exists_equiv_fixedPoints_of_semiconj`,
  `exists_equiv_fixedPoints_galoisField_of_semiconj`.
* `ff2023.tex`, §5.1, Definition 5.3 & Example 5.4: `chebyshev_T_recurrence`,
  `chebyshev_T_small_examples`.
* `ff2023.tex`, §5.1, Proposition 5.5 & Corollary 5.6: `chebyshev_T_eval_cos`,
  `chebyshev_T_comp`, `chebyshev_T_comp_iterate`, `chebMap`, `chebMap_comp`, `chebMap_iterate`.
* `ff2023.tex`, §5.1, Proposition 5.7: `cosPiMap`, `continuous_cosPiMap`, `strictAnti_cosPiMap`,
  `bijective_cosPiMap`, `semiconj_cosPiMap_sawtooth_chebMap`, `chebMap_goesUpAndDown`.
* `ff2023.tex`, §5.1, Corollary 5.8: `bijChebyshev`, `bijChebyshev_pow_eq`,
  `exists_equiv_fixedPoints_chebMap`, `exists_equiv_fixedPoints_chebMap_galoisField`.
* `ff2023.tex`, §5.1, Proposition 5.9: `fixedPoints_chebMap_iterate_eq_range`,
  `strictAnti_cosPiMap_fixedPt`, `chebyshev_T_pow_eq_X_add_prod`,
  `chebyshev_T_pow_eval_eq_add_prod`, `chebyshev_T_pow_eq_X_add_even_odd_prod`,
  `chebyshev_T_pow_eval_eq_add_even_odd_prod`, `chebyshev_T_two_pow_eq_X_add_prod`,
  `chebyshev_T_two_pow_eval_eq_add_prod`.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped BigOperators
open Polynomial Polynomial.Chebyshev

/-! ### 1. Functions Going Up and Down $p$ Times and Topological Conjugacy -/

/-- A self-map `f : Set.Icc u v → Set.Icc u v` goes up and down `p` times (`u < v`) if `f` is
continuous, has a finite fixed-point set of cardinality `p`, and admits a strictly increasing
partition `u = z 0 < z 1 < ... < z p = v` mapping partition points into `{u, v}`, such that `f` is
strictly monotone or strictly antitone on each subinterval `[z k, z (k + 1)]` and has a unique
fixed point in each `[z k, z (k + 1)]`. -/
def GoesUpAndDown (u v : ℝ) (p : ℕ) (f : Set.Icc u v → Set.Icc u v) : Prop :=
  u < v ∧ Continuous f ∧
    (Function.fixedPoints f).Finite ∧ (Function.fixedPoints f).ncard = p ∧
    ∃ z : Fin (p + 1) → Set.Icc u v,
      (z 0 : ℝ) = u ∧ (z (Fin.last p) : ℝ) = v ∧ StrictMono z ∧
      (∀ k : Fin (p + 1), (f (z k) : ℝ) = u ∨ (f (z k) : ℝ) = v) ∧
      (∀ k : Fin p,
        StrictMonoOn f (Set.Icc (z k.castSucc) (z k.succ)) ∨
          StrictAntiOn f (Set.Icc (z k.castSucc) (z k.succ))) ∧
      (∀ k : Fin p, ∃! y : Set.Icc u v,
        y ∈ Set.Icc (z k.castSucc) (z k.succ) ∧ Function.IsFixedPt f y)

/-- Unfolding equation for `GoesUpAndDown`. -/
theorem goesUpAndDown_def (u v : ℝ) (p : ℕ) (f : Set.Icc u v → Set.Icc u v) :
    GoesUpAndDown u v p f =
      (u < v ∧ Continuous f ∧
        (Function.fixedPoints f).Finite ∧ (Function.fixedPoints f).ncard = p ∧
        ∃ z : Fin (p + 1) → Set.Icc u v,
          (z 0 : ℝ) = u ∧ (z (Fin.last p) : ℝ) = v ∧ StrictMono z ∧
          (∀ k : Fin (p + 1), (f (z k) : ℝ) = u ∨ (f (z k) : ℝ) = v) ∧
          (∀ k : Fin p,
            StrictMonoOn f (Set.Icc (z k.castSucc) (z k.succ)) ∨
              StrictAntiOn f (Set.Icc (z k.castSucc) (z k.succ))) ∧
          (∀ k : Fin p, ∃! y : Set.Icc u v,
            y ∈ Set.Icc (z k.castSucc) (z k.succ) ∧ Function.IsFixedPt f y)) := by
  rfl

/-- Equivalence characterizing `GoesUpAndDown`. -/
@[simp, grind =]
theorem goesUpAndDown_iff (u v : ℝ) (p : ℕ) (f : Set.Icc u v → Set.Icc u v) :
    GoesUpAndDown u v p f ↔
      u < v ∧ Continuous f ∧
        (Function.fixedPoints f).Finite ∧ (Function.fixedPoints f).ncard = p ∧
        ∃ z : Fin (p + 1) → Set.Icc u v,
          (z 0 : ℝ) = u ∧ (z (Fin.last p) : ℝ) = v ∧ StrictMono z ∧
          (∀ k : Fin (p + 1), (f (z k) : ℝ) = u ∨ (f (z k) : ℝ) = v) ∧
          (∀ k : Fin p,
            StrictMonoOn f (Set.Icc (z k.castSucc) (z k.succ)) ∨
              StrictAntiOn f (Set.Icc (z k.castSucc) (z k.succ))) ∧
          (∀ k : Fin p, ∃! y : Set.Icc u v,
            y ∈ Set.Icc (z k.castSucc) (z k.succ) ∧ Function.IsFixedPt f y) := by
  rfl

/-- For `p ≥ 2`, the piecewise-linear sawtooth map `sawtooth p` on `[0, 1]` goes up and down `p`
times with uniform partition `z k = k / p`. -/
theorem sawtooth_goesUpAndDown {p : ℕ} (hp : 2 ≤ p) :
    GoesUpAndDown 0 1 p (sawtooth p) := by
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  have hiter1 : (sawtooth p)^[1] = sawtooth p := Function.iterate_one (sawtooth p)
  refine ⟨zero_lt_one, continuous_sawtooth p, ?_, ?_, ?_⟩
  · rw [← hiter1]
    exact finite_fixedPoints_sawtooth_iterate hp (le_refl 1)
  · rw [← hiter1, ncard_fixedPoints_sawtooth_iterate hp (le_refl 1), pow_one]
  · let z : Fin (p + 1) → unitInterval := fun k ↦
      ⟨(k.1 : ℝ) / p,
        ⟨div_nonneg (Nat.cast_nonneg k.1) hp_pos.le,
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.2) hp_pos.le⟩⟩
    refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [z]
    · simp [z, div_self hp_pos.ne']
    · intro i j hij
      change (i.1 : ℝ) / p < (j.1 : ℝ) / p
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) hp_pos
    · intro k
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.2) with hk_lt | hk_eq
      · have hxL : (k.1 : ℝ) / p ≤ (z k : ℝ) := le_refl _
        have hxR : (z k : ℝ) ≤ (k.1 + 1 : ℝ) / p := by
          change (k.1 : ℝ) / p ≤ (k.1 + 1 : ℝ) / p
          exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
        by_cases hev : Even k.1
        · left
          rw [sawtooth_apply_of_even hp1 hk_lt hev hxL hxR]
          change (p : ℝ) * ((k.1 : ℝ) / p) - k.1 = 0
          field_simp
          ring
        · right
          rw [sawtooth_apply_of_odd hp1 hk_lt (Nat.not_even_iff_odd.mp hev) hxL hxR]
          change (k.1 : ℝ) + 1 - (p : ℝ) * ((k.1 : ℝ) / p) = 1
          field_simp
          ring
      · have hzk : z k = 1 := Subtype.ext (by simp [z, hk_eq, div_self hp_pos.ne'])
        rw [hzk, sawtooth_one hp1]
        split_ifs <;> simp
    · intro k
      by_cases hev : Even k.1
      · left
        intro x hx y hy hxy
        have hxL : (k.1 : ℝ) / p ≤ x.1 := Subtype.coe_le_coe.mpr hx.1
        have hxR : x.1 ≤ (k.1 + 1 : ℝ) / p := by
          have h := Subtype.coe_le_coe.mpr hx.2
          simpa [z, Nat.cast_add, Nat.cast_one] using h
        have hyL : (k.1 : ℝ) / p ≤ y.1 := Subtype.coe_le_coe.mpr hy.1
        have hyR : y.1 ≤ (k.1 + 1 : ℝ) / p := by
          have h := Subtype.coe_le_coe.mpr hy.2
          simpa [z, Nat.cast_add, Nat.cast_one] using h
        have hx_val := sawtooth_apply_of_even hp1 k.2 hev hxL hxR
        have hy_val := sawtooth_apply_of_even hp1 k.2 hev hyL hyR
        change (sawtooth p x : ℝ) < (sawtooth p y : ℝ)
        rw [hx_val, hy_val]
        have hlt : x.1 < y.1 := Subtype.coe_lt_coe.mpr hxy
        nlinarith
      · right
        intro x hx y hy hxy
        have hodd : Odd k.1 := Nat.not_even_iff_odd.mp hev
        have hxL : (k.1 : ℝ) / p ≤ x.1 := Subtype.coe_le_coe.mpr hx.1
        have hxR : x.1 ≤ (k.1 + 1 : ℝ) / p := by
          have h := Subtype.coe_le_coe.mpr hx.2
          simpa [z, Nat.cast_add, Nat.cast_one] using h
        have hyL : (k.1 : ℝ) / p ≤ y.1 := Subtype.coe_le_coe.mpr hy.1
        have hyR : y.1 ≤ (k.1 + 1 : ℝ) / p := by
          have h := Subtype.coe_le_coe.mpr hy.2
          simpa [z, Nat.cast_add, Nat.cast_one] using h
        have hx_val := sawtooth_apply_of_odd hp1 k.2 hodd hxL hxR
        have hy_val := sawtooth_apply_of_odd hp1 k.2 hodd hyL hyR
        change (sawtooth p y : ℝ) < (sawtooth p x : ℝ)
        rw [hx_val, hy_val]
        have hlt : x.1 < y.1 := Subtype.coe_lt_coe.mpr hxy
        nlinarith
    · intro k
      let k' : Fin (p ^ 1) := ⟨k.1, by simp [k.2]⟩
      refine ⟨fixedPt hp (le_refl 1) k', ⟨?_, ?_⟩, ?_⟩
      · have hb := fixedPtGen_bounds hp (evenRange p) (le_refl 1) k'
        constructor
        · rw [← Subtype.coe_le_coe]
          change (k.1 : ℝ) / p ≤ (fixedPt hp (le_refl 1) k' : ℝ)
          simpa [fixedPt_def, k'] using hb.1
        · rw [← Subtype.coe_le_coe]
          change (fixedPt hp (le_refl 1) k' : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / p
          simpa [fixedPt_def, k', Nat.cast_add, Nat.cast_one] using hb.2.1
      · rw [← hiter1]
        exact isFixedPt_sawtooth_iterate_fixedPt hp (le_refl 1) k'
      · rintro y ⟨⟨hyL, hyR⟩, hy_fp⟩
        have hy_mem : y ∈ Function.fixedPoints (sawtooth p)^[1] := by simpa [hiter1] using hy_fp
        rw [fixedPoints_sawtooth_iterate_eq_range hp (le_refl 1)] at hy_mem
        obtain ⟨m, rfl⟩ := hy_mem
        have hm_bounds := fixedPtGen_bounds hp (evenRange p) (le_refl 1) m
        have hmL : (k.1 : ℝ) / p ≤ (fixedPtGen hp (evenRange p) (le_refl 1) m : ℝ) := by
          have h := Subtype.coe_le_coe.mpr hyL
          simpa [z, fixedPt_def] using h
        have hmR : (fixedPtGen hp (evenRange p) (le_refl 1) m : ℝ) ≤ ((k.1 : ℝ) + 1) / p := by
          have h := Subtype.coe_le_coe.mpr hyR
          simpa [z, fixedPt_def, Nat.cast_add, Nat.cast_one] using h
        have hmk : m = k' := by
          ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt1 : m.1 + 1 < p ^ 1 := by simp only [pow_one]; exact lt_of_le_of_lt hlt k.2
            have hstrict := hm_bounds.2.2.2 hlt1
            have hle : ((m.1 : ℝ) + 1) / p ≤ (k.1 : ℝ) / p := by
              rw [div_le_div_iff_of_pos_right hp_pos]
              exact_mod_cast (hlt : m.1 + 1 ≤ k.1)
            simp only [pow_one] at hstrict
            linarith
          · have hpos : 0 < m.1 := by omega
            have hstrict := hm_bounds.2.2.1 hpos
            have hle : ((k.1 : ℝ) + 1) / p ≤ (m.1 : ℝ) / p := by
              rw [div_le_div_iff_of_pos_right hp_pos]
              exact_mod_cast (hgt : k.1 + 1 ≤ m.1)
            simp only [pow_one] at hstrict
            linarith
        rw [hmk]

/-- Every continuous bijection between closed intervals `[u₁, v₁]` and `[u₂, v₂]` is a
homeomorphism. -/
noncomputable def homeomorphOfContinuousBijective {u₁ v₁ u₂ v₂ : ℝ}
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂} (hcont : Continuous h) (hh : Function.Bijective h) :
    Set.Icc u₁ v₁ ≃ₜ Set.Icc u₂ v₂ :=
  let _ : CompactSpace (Set.Icc u₁ v₁) := isCompact_iff_compactSpace.mp isCompact_Icc
  hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hh)

/-- Underlying evaluation of `homeomorphOfContinuousBijective` agrees with `h`. -/
@[simp]
theorem homeomorphOfContinuousBijective_apply {u₁ v₁ u₂ v₂ : ℝ}
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂} (hcont : Continuous h) (hh : Function.Bijective h)
    (x : Set.Icc u₁ v₁) :
    homeomorphOfContinuousBijective hcont hh x = h x := by
  rfl

/-- Any continuous bijection between closed real intervals `[u₁, v₁]` (`u₁ ≤ v₁`) and `[u₂, v₂]`
is either strictly increasing or strictly decreasing. -/
theorem strictMono_or_strictAnti_of_continuous_bijective {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ≤ v₁)
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂} (hcont : Continuous h) (hh : Function.Bijective h) :
    StrictMono h ∨ StrictAnti h := by
  let _ : Fact (u₁ ≤ v₁) := ⟨hu₁⟩
  let _ : ConnectedSpace (Set.Icc u₁ v₁) := Subtype.connectedSpace (isConnected_Icc hu₁)
  exact hcont.strictMono_of_inj hh.injective

/-- Specialization of `strictMono_or_strictAnti_of_continuous_bijective` to continuous bijections
`unitInterval → Set.Icc u v`. -/
theorem strictMono_or_strictAnti_unitInterval {u v : ℝ}
    {h : unitInterval → Set.Icc u v} (hcont : Continuous h) (hh : Function.Bijective h) :
    StrictMono h ∨ StrictAnti h :=
  strictMono_or_strictAnti_of_continuous_bijective zero_le_one hcont hh

/-! ### 2. Fixed-Point Equivalence and Finite-Field Bijection Under Conjugacy -/

/-- A bijective semiconjugacy `h ∘ g = f ∘ h` induces an equivalence between the fixed points of
`g^[n]` and the fixed points of `f^[n]` for every `n : ℕ`. -/
noncomputable def fixedPointsEquivOfSemiconj {α β : Type*} {g : α → α} {f : β → β} {h : α → β}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h g f) (n : ℕ) :
    Function.fixedPoints g^[n] ≃ Function.fixedPoints f^[n] := by
  let e := Equiv.ofBijective h hh
  have hiter : Function.Semiconj h g^[n] f^[n] := hconj.iterate_right n
  refine
    { toFun := fun x ↦ ⟨e x.1, ?_⟩
      invFun := fun y ↦ ⟨e.symm y.1, ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  · change f^[n] (h x.1) = h x.1
    rw [← hiter x.1, x.2]
  · change g^[n] (e.symm y.1) = e.symm y.1
    apply hh.injective
    have he : h (e.symm y.1) = y.1 := e.apply_symm_apply y.1
    rw [hiter (e.symm y.1), he, y.2]

/-- Underlying evaluation of `fixedPointsEquivOfSemiconj` agrees with `h`. -/
@[simp, grind =]
theorem fixedPointsEquivOfSemiconj_apply_coe {α β : Type*} {g : α → α} {f : β → β} {h : α → β}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h g f) (n : ℕ)
    (x : Function.fixedPoints g^[n]) :
    (fixedPointsEquivOfSemiconj hh hconj n x : β) = h x.1 := by
  rfl

/-- Applying `h` to `(fixedPointsEquivOfSemiconj hh hconj n).symm y` recovers `y`. -/
theorem fixedPointsEquivOfSemiconj_symm_apply_h {α β : Type*} {g : α → α} {f : β → β}
    {h : α → β} (hh : Function.Bijective h) (hconj : Function.Semiconj h g f) (n : ℕ)
    (y : Function.fixedPoints f^[n]) :
    h (fixedPointsEquivOfSemiconj hh hconj n |>.symm y : α) = y.1 :=
  (Equiv.ofBijective h hh).apply_symm_apply y.1

private lemma strictMono_endpoints_of_surjective {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ≤ v₁) (hu₂ : u₂ ≤ v₂)
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂} (hmono : StrictMono h) (hsurj : Function.Surjective h) :
    h ⟨u₁, Set.left_mem_Icc.mpr hu₁⟩ = ⟨u₂, Set.left_mem_Icc.mpr hu₂⟩ ∧
      h ⟨v₁, Set.right_mem_Icc.mpr hu₁⟩ = ⟨v₂, Set.right_mem_Icc.mpr hu₂⟩ := by
  constructor
  · obtain ⟨x, hx⟩ := hsurj ⟨u₂, Set.left_mem_Icc.mpr hu₂⟩
    apply le_antisymm
    · rw [← hx]
      exact hmono.monotone (show (⟨u₁, Set.left_mem_Icc.mpr hu₁⟩ : Set.Icc u₁ v₁) ≤ x from x.2.1)
    · exact (h ⟨u₁, Set.left_mem_Icc.mpr hu₁⟩).2.1
  · obtain ⟨x, hx⟩ := hsurj ⟨v₂, Set.right_mem_Icc.mpr hu₂⟩
    apply le_antisymm
    · exact (h ⟨v₁, Set.right_mem_Icc.mpr hu₁⟩).2.2
    · rw [← hx]
      exact hmono.monotone (show x ≤ (⟨v₁, Set.right_mem_Icc.mpr hu₁⟩ : Set.Icc u₁ v₁) from x.2.2)

private lemma strictAnti_endpoints_of_surjective {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ≤ v₁) (hu₂ : u₂ ≤ v₂)
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂} (hanti : StrictAnti h) (hsurj : Function.Surjective h) :
    h ⟨u₁, Set.left_mem_Icc.mpr hu₁⟩ = ⟨v₂, Set.right_mem_Icc.mpr hu₂⟩ ∧
      h ⟨v₁, Set.right_mem_Icc.mpr hu₁⟩ = ⟨u₂, Set.left_mem_Icc.mpr hu₂⟩ := by
  constructor
  · obtain ⟨x, hx⟩ := hsurj ⟨v₂, Set.right_mem_Icc.mpr hu₂⟩
    apply le_antisymm
    · exact (h ⟨u₁, Set.left_mem_Icc.mpr hu₁⟩).2.2
    · rw [← hx]
      exact hanti.antitone (show (⟨u₁, Set.left_mem_Icc.mpr hu₁⟩ : Set.Icc u₁ v₁) ≤ x from x.2.1)
  · obtain ⟨x, hx⟩ := hsurj ⟨u₂, Set.left_mem_Icc.mpr hu₂⟩
    apply le_antisymm
    · rw [← hx]
      exact hanti.antitone (show x ≤ (⟨v₁, Set.right_mem_Icc.mpr hu₁⟩ : Set.Icc u₁ v₁) from x.2.2)
    · exact (h ⟨v₁, Set.right_mem_Icc.mpr hu₁⟩).2.1

/-- `GoesUpAndDown` is preserved under topological conjugacy by any continuous bijection between
non-degenerate closed intervals. -/
theorem GoesUpAndDown.of_semiconj {u₁ v₁ u₂ v₂ : ℝ} {p : ℕ}
    {g : Set.Icc u₁ v₁ → Set.Icc u₁ v₁} {f : Set.Icc u₂ v₂ → Set.Icc u₂ v₂}
    {h : Set.Icc u₁ v₁ → Set.Icc u₂ v₂}
    (hg : GoesUpAndDown u₁ v₁ p g) (hu₂ : u₂ < v₂)
    (hcont : Continuous h) (hh : Function.Bijective h) (hconj : Function.Semiconj h g f) :
    GoesUpAndDown u₂ v₂ p f := by
  obtain ⟨hu₁, hg_cont, hg_fin, hg_ncard, z, hz0, hzp, hz_mono, hz_end, hz_mon, hz_fp⟩ := hg
  let H := homeomorphOfContinuousBijective hcont hh
  have hH_symm : ∀ y : Set.Icc u₂ v₂, h (H.symm y) = y := fun y ↦ H.apply_symm_apply y
  have hsymm_h : ∀ x : Set.Icc u₁ v₁, H.symm (h x) = x := fun x ↦ H.symm_apply_apply x
  have hf_eq : ∀ y : Set.Icc u₂ v₂, f y = h (g (H.symm y)) := by
    intro y
    conv_lhs => rw [← hH_symm y]
    exact (hconj (H.symm y)).symm
  have hf_cont : Continuous f := by
    have hfn : f = fun y ↦ h (g (H.symm y)) := funext hf_eq
    rw [hfn]
    exact hcont.comp (hg_cont.comp H.symm.continuous)
  have hfp_img : Function.fixedPoints f = h '' Function.fixedPoints g := by
    ext y
    constructor
    · intro hy
      refine ⟨H.symm y, ?_, hH_symm y⟩
      change g (H.symm y) = H.symm y
      apply hh.injective
      rw [hconj (H.symm y), hH_symm y]
      exact hy
    · rintro ⟨x, hx, rfl⟩
      change f (h x) = h x
      rw [← hconj x, hx]
  have hf_fin : (Function.fixedPoints f).Finite := by
    rw [hfp_img]
    exact hg_fin.image h
  have hf_ncard : (Function.fixedPoints f).ncard = p := by
    rw [hfp_img, Set.ncard_image_of_injective _ hh.injective, hg_ncard]
  refine ⟨hu₂, hf_cont, hf_fin, hf_ncard, ?_⟩
  rcases strictMono_or_strictAnti_of_continuous_bijective hu₁.le hcont hh with hmono | hanti
  · obtain ⟨hbot, htop⟩ := strictMono_endpoints_of_surjective hu₁.le hu₂.le hmono hh.surjective
    have hsymm_mono : StrictMono H.symm := by
      intro y₁ y₂ hy
      by_contra hnot
      have hle : H.symm y₂ ≤ H.symm y₁ := not_lt.mp hnot
      have : h (H.symm y₂) ≤ h (H.symm y₁) := hmono.monotone hle
      rw [hH_symm, hH_symm] at this
      exact not_lt_of_ge this hy
    refine ⟨fun k ↦ h (z k), ?_, ?_, hmono.comp hz_mono, ?_, ?_, ?_⟩
    · dsimp only
      have hz0_sub : z 0 = ⟨u₁, Set.left_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hz0
      rw [hz0_sub, hbot]
    · dsimp only
      have hzp_sub : z (Fin.last p) = ⟨v₁, Set.right_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hzp
      rw [hzp_sub, htop]
    · intro k
      dsimp only
      rw [← hconj (z k)]
      rcases hz_end k with hgu | hgv
      · left
        have hsub : g (z k) = ⟨u₁, Set.left_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hgu
        rw [hsub, hbot]
      · right
        have hsub : g (z k) = ⟨v₁, Set.right_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hgv
        rw [hsub, htop]
    · intro k
      dsimp only
      have hmaps : Set.MapsTo H.symm (Set.Icc (h (z k.castSucc)) (h (z k.succ)))
          (Set.Icc (z k.castSucc) (z k.succ)) := by
        rintro y ⟨hy1, hy2⟩
        exact ⟨hsymm_h (z k.castSucc) ▸ hsymm_mono.monotone hy1,
          hsymm_h (z k.succ) ▸ hsymm_mono.monotone hy2⟩
      rcases hz_mon k with hgm | hga
      · left
        intro y₁ hy₁ y₂ hy₂ hy
        rw [hf_eq y₁, hf_eq y₂]
        exact hmono (hgm (hmaps hy₁) (hmaps hy₂) (hsymm_mono hy))
      · right
        intro y₁ hy₁ y₂ hy₂ hy
        rw [hf_eq y₁, hf_eq y₂]
        exact hmono (hga (hmaps hy₁) (hmaps hy₂) (hsymm_mono hy))
    · intro k
      dsimp only
      obtain ⟨x, ⟨hx_mem, hx_fp⟩, hx_uniq⟩ := hz_fp k
      refine ⟨h x, ⟨⟨hmono.monotone hx_mem.1, hmono.monotone hx_mem.2⟩, ?_⟩, ?_⟩
      · change f (h x) = h x
        rw [← hconj x, hx_fp]
      · rintro y ⟨⟨hy1, hy2⟩, hy_fp⟩
        have hx' : H.symm y = x := by
          apply hx_uniq (H.symm y)
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have := hsymm_mono.monotone hy1
            rwa [hsymm_h] at this
          · have := hsymm_mono.monotone hy2
            rwa [hsymm_h] at this
          · change g (H.symm y) = H.symm y
            apply hh.injective
            rw [hconj (H.symm y), hH_symm, hy_fp]
        rw [← hx', hH_symm]
  · obtain ⟨hbot, htop⟩ := strictAnti_endpoints_of_surjective hu₁.le hu₂.le hanti hh.surjective
    have hsymm_anti : StrictAnti H.symm := by
      intro y₁ y₂ hy
      by_contra hnot
      have hle : H.symm y₁ ≤ H.symm y₂ := not_lt.mp hnot
      have : h (H.symm y₂) ≤ h (H.symm y₁) := hanti.antitone hle
      rw [hH_symm, hH_symm] at this
      exact not_lt_of_ge this hy
    refine ⟨fun k ↦ h (z k.rev), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [Fin.rev_zero]
      have hzp_sub : z (Fin.last p) = ⟨v₁, Set.right_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hzp
      rw [hzp_sub, htop]
    · dsimp only
      rw [Fin.rev_last]
      have hz0_sub : z 0 = ⟨u₁, Set.left_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hz0
      rw [hz0_sub, hbot]
    · intro i j hij
      exact hanti (hz_mono (Fin.rev_lt_rev.mpr hij))
    · intro k
      dsimp only
      rw [← hconj (z k.rev)]
      rcases hz_end k.rev with hgu | hgv
      · right
        have hsub : g (z k.rev) = ⟨u₁, Set.left_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hgu
        rw [hsub, hbot]
      · left
        have hsub : g (z k.rev) = ⟨v₁, Set.right_mem_Icc.mpr hu₁.le⟩ := Subtype.ext hgv
        rw [hsub, htop]
    · intro k
      dsimp only
      rw [Fin.rev_castSucc k, Fin.rev_succ k]
      have hmaps : Set.MapsTo H.symm (Set.Icc (h (z k.rev.succ)) (h (z k.rev.castSucc)))
          (Set.Icc (z k.rev.castSucc) (z k.rev.succ)) := by
        rintro y ⟨hy1, hy2⟩
        exact ⟨hsymm_h (z k.rev.castSucc) ▸ hsymm_anti.antitone hy2,
          hsymm_h (z k.rev.succ) ▸ hsymm_anti.antitone hy1⟩
      rcases hz_mon k.rev with hgm | hga
      · left
        intro y₁ hy₁ y₂ hy₂ hy
        rw [hf_eq y₁, hf_eq y₂]
        exact hanti (hgm (hmaps hy₂) (hmaps hy₁) (hsymm_anti hy))
      · right
        intro y₁ hy₁ y₂ hy₂ hy
        rw [hf_eq y₁, hf_eq y₂]
        exact hanti (hga (hmaps hy₂) (hmaps hy₁) (hsymm_anti hy))
    · intro k
      dsimp only
      rw [Fin.rev_castSucc k, Fin.rev_succ k]
      obtain ⟨x, ⟨hx_mem, hx_fp⟩, hx_uniq⟩ := hz_fp k.rev
      refine ⟨h x, ⟨⟨hanti.antitone hx_mem.2, hanti.antitone hx_mem.1⟩, ?_⟩, ?_⟩
      · change f (h x) = h x
        rw [← hconj x, hx_fp]
      · rintro y ⟨⟨hy1, hy2⟩, hy_fp⟩
        have hx' : H.symm y = x := by
          apply hx_uniq (H.symm y)
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have := hsymm_anti.antitone hy2
            rwa [hsymm_h] at this
          · have := hsymm_anti.antitone hy1
            rwa [hsymm_h] at this
          · change g (H.symm y) = H.symm y
            apply hh.injective
            rw [hconj (H.symm y), hH_symm, hy_fp]
        rw [← hx', hH_symm]

/-- Any map `f : Set.Icc u v → Set.Icc u v` (`u < v`) topologically conjugate to `sawtooth p`
(`p ≥ 2`) via a continuous bijection `h : unitInterval → Set.Icc u v` goes up and down `p`
times. -/
theorem goesUpAndDown_of_semiconj {p : ℕ} (hp : 2 ≤ p) {u v : ℝ} (huv : u < v)
    {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hcont : Continuous h) (hh : Function.Bijective h)
    (hconj : Function.Semiconj h (sawtooth p) f) :
    GoesUpAndDown u v p f :=
  (sawtooth_goesUpAndDown hp).of_semiconj huv hcont hh hconj

/-- Explicit bijection $B_f = B_\alpha \circ h^{-1} : \mathrm{FP}(f^n) \simeq F$ for a map `f`
semiconjugate to `sawtooth p` via a bijection `h : unitInterval → Set.Icc u v`. -/
noncomputable def bijConjugate {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f) :
    Function.fixedPoints f^[n] ≃ F :=
  (fixedPointsEquivOfSemiconj hh hconj n).symm.trans (bijAlpha hp hn hcard hα)

/-- Unfolding equation for `bijConjugate`. -/
theorem bijConjugate_def {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f) :
    bijConjugate hp hn hcard hα hh hconj =
      (fixedPointsEquivOfSemiconj hh hconj n).symm.trans (bijAlpha hp hn hcard hα) := by
  rfl

/-- Evaluating `bijConjugate` at the image of `x ∈ FP(g_p^n)` under `h` recovers `bijAlpha x`. -/
@[simp, grind =]
theorem bijConjugate_fixedPointsEquivOfSemiconj {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f)
    (x : Function.fixedPoints (sawtooth p)^[n]) :
    bijConjugate hp hn hcard hα hh hconj (fixedPointsEquivOfSemiconj hh hconj n x) =
      bijAlpha hp hn hcard hα x := by
  simp [bijConjugate_def]

/-- For every fixed point `y ∈ FP(f^n)`, `bijConjugate` intertwines `f` with the Frobenius `p`-th
power map: `(B_f(y))^p = B_f(f(y))`. -/
theorem bijConjugate_pow_eq {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f)
    (y : Function.fixedPoints f^[n]) :
    (bijConjugate hp hn hcard hα hh hconj y) ^ p =
      bijConjugate hp hn hcard hα hh hconj ⟨f y.1, mapsTo_fixedPoints_iterate f n y.2⟩ := by
  set e := fixedPointsEquivOfSemiconj hh hconj n
  set x := e.symm y
  have hy_eq : y = e x := (e.apply_symm_apply y).symm
  have hfy_eq :
      (⟨f y.1, mapsTo_fixedPoints_iterate f n y.2⟩ : Function.fixedPoints f^[n]) =
        e ⟨sawtooth p x.1, mapsTo_fixedPoints_iterate (sawtooth p) n x.2⟩ := by
    apply Subtype.ext
    change f y.1 = h (sawtooth p x.1)
    rw [hy_eq]
    exact (hconj x.1).symm
  rw [hfy_eq, hy_eq, bijConjugate_fixedPointsEquivOfSemiconj,
    bijConjugate_fixedPointsEquivOfSemiconj]
  exact bijAlpha_pow_eq hp hn hcard hα x

/-- Every finite field `F` of cardinality `p ^ n` (`p` prime, `n ≥ 1`) contains a primitive
`(p ^ n - 1)`-th root of unity. -/
theorem exists_isPrimitiveRoot_of_card_eq_prime_pow (F : Type*) [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    ∃ α : F, IsPrimitiveRoot α (p ^ n - 1) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Fˣ)
  exact ⟨(u : F), (isPrimitiveRoot_iff_generates_units hp hn hcard).mpr ⟨u, rfl, hu⟩⟩

/-- Existence of a bijection `B_f : FP(f^n) ≃ F` satisfying `(B_f(y))^p = B_f(f(y))` for any
finite field `F` of cardinality `p ^ n` and any self-map `f` bijectively semiconjugate to
`sawtooth p`. -/
theorem exists_equiv_fixedPoints_of_semiconj (F : Type*) [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n)
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f) :
    ∃ B : Function.fixedPoints f^[n] ≃ F,
      ∀ y : Function.fixedPoints f^[n],
        (B y) ^ p = B ⟨f y.1, mapsTo_fixedPoints_iterate f n y.2⟩ := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_card_eq_prime_pow F hp hn hcard
  exact ⟨bijConjugate hp hn hcard hα hh hconj, bijConjugate_pow_eq hp hn hcard hα hh hconj⟩

/-- Specialization of `exists_equiv_fixedPoints_of_semiconj` to `GaloisField p n`. -/
theorem exists_equiv_fixedPoints_galoisField_of_semiconj
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {u v : ℝ} {f : Set.Icc u v → Set.Icc u v} {h : unitInterval → Set.Icc u v}
    (hh : Function.Bijective h) (hconj : Function.Semiconj h (sawtooth p) f) :
    ∃ B : Function.fixedPoints f^[n] ≃ GaloisField p n,
      ∀ y : Function.fixedPoints f^[n],
        (B y) ^ p = B ⟨f y.1, mapsTo_fixedPoints_iterate f n y.2⟩ := by
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n (by omega)
  exact exists_equiv_fixedPoints_of_semiconj (GaloisField p n) Fact.out hn hcard hh hconj

/-! ### 3. Chebyshev Polynomials of the First Kind and Semiconjugacy with $g_p$ -/

/-- Three-term recurrence relation for the real Chebyshev polynomials $T_k \in \mathbb{R}[X]$:
$T_0 = 1$, $T_1 = X$, and $T_{k + 2} = 2 X T_{k + 1} - T_k$. -/
theorem chebyshev_T_recurrence :
    T ℝ 0 = 1 ∧ T ℝ 1 = X ∧ ∀ k : ℕ, T ℝ (k + 2 : ℕ) = 2 * X * T ℝ (k + 1 : ℕ) - T ℝ k := by
  refine ⟨T_zero ℝ, T_one ℝ, fun k ↦ ?_⟩
  push_cast
  exact T_add_two ℝ k

/-- Explicit formulas for the Chebyshev polynomials $T_2, \dots, T_6 \in \mathbb{R}[X]$. -/
theorem chebyshev_T_small_examples :
    T ℝ 2 = 2 * X ^ 2 - 1 ∧
      T ℝ 3 = 4 * X ^ 3 - 3 * X ∧
      T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 ∧
      T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X ∧
      T ℝ 6 = 32 * X ^ 6 - 48 * X ^ 4 + 18 * X ^ 2 - 1 := by
  have h2 : T ℝ 2 = 2 * X ^ 2 - 1 := T_two ℝ
  have h3 : T ℝ 3 = 4 * X ^ 3 - 3 * X := by
    have := T_add_two ℝ 1
    norm_num at this
    rw [this, h2]
    ring
  have h4 : T ℝ 4 = 8 * X ^ 4 - 8 * X ^ 2 + 1 := by
    have := T_add_two ℝ 2
    norm_num at this
    rw [this, h3, h2]
    ring
  have h5 : T ℝ 5 = 16 * X ^ 5 - 20 * X ^ 3 + 5 * X := by
    have := T_add_two ℝ 3
    norm_num at this
    rw [this, h4, h3]
    ring
  have h6 : T ℝ 6 = 32 * X ^ 6 - 48 * X ^ 4 + 18 * X ^ 2 - 1 := by
    have := T_add_two ℝ 4
    norm_num at this
    rw [this, h5, h4]
    ring
  exact ⟨h2, h3, h4, h5, h6⟩

/-- Trigonometric characterization of the Chebyshev polynomial $T_n$:
$\cos(n \theta) = T_n(\cos \theta)$. -/
theorem chebyshev_T_eval_cos (n : ℕ) (θ : ℝ) :
    Real.cos ((n : ℝ) * θ) = (T ℝ n).eval (Real.cos θ) := by
  simp [T_real_cos]

/-- Composition identity for Chebyshev polynomials: $T_m \circ T_n = T_{m n}$. -/
theorem chebyshev_T_comp (m n : ℕ) :
    (T ℝ m).comp (T ℝ n) = T ℝ (m * n : ℕ) := by
  push_cast
  exact (T_mul ℝ m n).symm

/-- Iterated polynomial composition identity: the $n$-fold composition of $T_p$ equals
$T_{p^n}$. -/
theorem chebyshev_T_comp_iterate (p n : ℕ) :
    (fun P : ℝ[X] ↦ (T ℝ p).comp P)^[n] X = T ℝ (p ^ n : ℕ) := by
  induction n with
  | zero =>
    simp [T_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, chebyshev_T_comp, pow_succ']

/-- Restriction of the Chebyshev polynomial $T_p$ to a self-map of $[-1, 1]$. -/
noncomputable def chebMap (p : ℕ) (y : Set.Icc (-1 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 :=
  ⟨(T ℝ p).eval y.1, eval_T_real_mem_Icc p y.2⟩

/-- Unfolding equation for `chebMap`. -/
theorem chebMap_def (p : ℕ) (y : Set.Icc (-1 : ℝ) 1) :
    chebMap p y = ⟨(T ℝ p).eval y.1, eval_T_real_mem_Icc p y.2⟩ := by
  rfl

/-- Underlying real value of `chebMap p y`. -/
@[simp, grind =]
theorem chebMap_val (p : ℕ) (y : Set.Icc (-1 : ℝ) 1) :
    (chebMap p y : ℝ) = (T ℝ p).eval y.1 := by
  rfl

/-- `chebMap p` is continuous on `[-1, 1]`. -/
@[continuity, fun_prop]
theorem continuous_chebMap (p : ℕ) : Continuous (chebMap p) :=
  ((T ℝ p).continuous.comp continuous_subtype_val).subtype_mk _

/-- Semigroup composition law for restricted Chebyshev maps:
`chebMap m ∘ chebMap n = chebMap (m * n)`. -/
theorem chebMap_comp (m n : ℕ) :
    chebMap m ∘ chebMap n = chebMap (m * n) := by
  ext y
  simp [← Polynomial.eval_comp, chebyshev_T_comp]

/-- The `n`-th iterate of `chebMap p` equals `chebMap (p ^ n)`. -/
theorem chebMap_iterate (p n : ℕ) :
    (chebMap p)^[n] = chebMap (p ^ n) := by
  induction n with
  | zero =>
    ext y
    simp [T_one]
  | succ n ih =>
    rw [Function.iterate_succ', ih, chebMap_comp, pow_succ']

/-- The continuous conjugacy $h : [0, 1] \to [-1, 1]$ given by $h(x) = \cos(\pi x)$. -/
noncomputable def cosPiMap (x : unitInterval) : Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.cos (Real.pi * x.1), ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩

/-- Unfolding equation for `cosPiMap`. -/
theorem cosPiMap_def (x : unitInterval) :
    cosPiMap x = ⟨Real.cos (Real.pi * x.1), ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩ := by
  rfl

/-- Underlying real value of `cosPiMap x`. -/
@[simp, grind =]
theorem cosPiMap_val (x : unitInterval) :
    (cosPiMap x : ℝ) = Real.cos (Real.pi * x.1) := by
  rfl

/-- `cosPiMap` is continuous on `[0, 1]`. -/
@[continuity, fun_prop]
theorem continuous_cosPiMap : Continuous cosPiMap :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _

/-- `cosPiMap` is strictly decreasing on `[0, 1]`. -/
theorem strictAnti_cosPiMap : StrictAnti cosPiMap := by
  intro x y hxy
  change Real.cos (Real.pi * y.1) < Real.cos (Real.pi * x.1)
  have hx_mem : Real.pi * x.1 ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_nonneg x.2.1, mul_le_of_le_one_right Real.pi_nonneg x.2.2⟩
  have hy_mem : Real.pi * y.1 ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_nonneg y.2.1, mul_le_of_le_one_right Real.pi_nonneg y.2.2⟩
  exact Real.strictAntiOn_cos hx_mem hy_mem (mul_lt_mul_of_pos_left hxy Real.pi_pos)

/-- `cosPiMap` is a bijection from `[0, 1]` onto `[-1, 1]`. -/
theorem bijective_cosPiMap : Function.Bijective cosPiMap := by
  refine ⟨strictAnti_cosPiMap.injective, fun y ↦ ?_⟩
  refine ⟨⟨Real.arccos y.1 / Real.pi,
    ⟨div_nonneg (Real.arccos_nonneg y.1) Real.pi_pos.le,
      div_le_one_of_le₀ (Real.arccos_le_pi y.1) Real.pi_pos.le⟩⟩, ?_⟩
  ext
  simp only [cosPiMap_val]
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  exact Real.cos_arccos y.2.1 y.2.2

/-- Topological conjugacy $T_p \circ \cos(\pi \cdot) = \cos(\pi g_p(\cdot))$ between the sawtooth
map `sawtooth p` on `[0, 1]` and the Chebyshev polynomial map `chebMap p` on `[-1, 1]`. -/
theorem semiconj_cosPiMap_sawtooth_chebMap (p : ℕ) :
    Function.Semiconj cosPiMap (sawtooth p) (chebMap p) := by
  intro x
  ext
  simp only [cosPiMap_val, chebMap_val, ← chebyshev_T_eval_cos]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hs0 : (sawtooth 0 x : ℝ) = 0 := by simp [sawtooth_def, sawtoothGen_def]
    rw [hs0]
    simp
  · have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    by_cases hx1 : x.1 = 1
    · have hx_eq : x = 1 := Subtype.ext hx1
      rw [hx1, hx_eq, sawtooth_one hp, mul_one]
      by_cases hev : Even (p - 1)
      · simp only [hev, ↓reduceIte, mul_one]
        obtain ⟨m, hm⟩ := hev
        have hp_odd : (p : ℝ) = 2 * (m : ℝ) + 1 := by
          have : p = m + m + 1 := by omega
          have hreal : (p : ℝ) = ((m + m + 1 : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hreal
          linarith
        rw [hp_odd]
        have harg : (2 * (m : ℝ) + 1) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_nat_mul_two_pi _ m]
      · have hodd : Odd (p - 1) := Nat.not_even_iff_odd.mp hev
        obtain ⟨m, hm⟩ := hodd
        have hp_even : (p : ℝ) = (m + 1 : ℕ) * 2 := by
          have : p = (m + 1) * 2 := by omega
          exact_mod_cast this
        simp only [hev, ↓reduceIte, mul_zero, Real.cos_zero, hp_even]
        have harg : ((m + 1 : ℕ) : ℝ) * 2 * Real.pi = 0 + (m + 1 : ℕ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_nat_mul_two_pi _ (m + 1), Real.cos_zero]
    · have hx_lt : x.1 < 1 := lt_of_le_of_ne x.2.2 hx1
      set k := ⌊(p : ℝ) * x.1⌋₊
      have hk_lt : k < p := (Nat.floor_lt (mul_nonneg hp_pos.le x.2.1)).mpr (by nlinarith)
      have hkL : (k : ℝ) / p ≤ x.1 := by
        rw [div_le_iff₀ hp_pos, mul_comm]
        exact Nat.floor_le (mul_nonneg hp_pos.le x.2.1)
      have hkR : x.1 ≤ (k + 1 : ℝ) / p := by
        rw [le_div_iff₀ hp_pos, mul_comm]
        exact (Nat.lt_floor_add_one ((p : ℝ) * x.1)).le
      by_cases hev : Even k
      · rw [sawtooth_apply_of_even hp hk_lt hev hkL hkR]
        obtain ⟨m, hm⟩ := hev
        have harg : Real.pi * ((p : ℝ) * x.1 - k) =
            (p : ℝ) * (Real.pi * x.1) - (m : ℕ) * (2 * Real.pi) := by
          rw [hm]
          push_cast
          ring
        rw [harg, Real.cos_sub_nat_mul_two_pi]
      · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
        rw [sawtooth_apply_of_odd hp hk_lt hodd hkL hkR]
        obtain ⟨m, hm⟩ := hodd
        have harg : Real.pi * ((k : ℝ) + 1 - (p : ℝ) * x.1) =
            -((p : ℝ) * (Real.pi * x.1)) + (m + 1 : ℕ) * (2 * Real.pi) := by
          rw [hm]
          push_cast
          ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- For `p ≥ 2`, the restricted Chebyshev polynomial `chebMap p` on `[-1, 1]` goes up and down `p`
times. -/
theorem chebMap_goesUpAndDown {p : ℕ} (hp : 2 ≤ p) :
    GoesUpAndDown (-1) 1 p (chebMap p) :=
  goesUpAndDown_of_semiconj hp (by norm_num) continuous_cosPiMap bijective_cosPiMap
    (semiconj_cosPiMap_sawtooth_chebMap p)

/-! ### 4. Finite-Field Bijections for Fixed Points of Chebyshev Polynomials -/

/-- Explicit bijection $B_{T_p} : \mathrm{FP}(T_p^n) \simeq F$ between the fixed points of the
iterated Chebyshev map on `[-1, 1]` and a finite field `F` of cardinality `p ^ n` equipped with a
primitive `(p ^ n - 1)`-th root of unity `α`. -/
noncomputable def bijChebyshev {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    Function.fixedPoints (chebMap p)^[n] ≃ F :=
  bijConjugate hp hn hcard hα bijective_cosPiMap (semiconj_cosPiMap_sawtooth_chebMap p)

/-- Unfolding equation for `bijChebyshev`. -/
theorem bijChebyshev_def {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1)) :
    bijChebyshev hp hn hcard hα =
      bijConjugate hp hn hcard hα bijective_cosPiMap (semiconj_cosPiMap_sawtooth_chebMap p) := by
  rfl

/-- `bijChebyshev` intertwines `chebMap p` with the Frobenius `p`-th power map on `F`:
`(B_{T_p}(y))^p = B_{T_p}(T_p(y))`. -/
theorem bijChebyshev_pow_eq {F : Type*} [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = p ^ n) {α : F} (hα : IsPrimitiveRoot α (p ^ n - 1))
    (y : Function.fixedPoints (chebMap p)^[n]) :
    (bijChebyshev hp hn hcard hα y) ^ p =
      bijChebyshev hp hn hcard hα
        ⟨chebMap p y.1, mapsTo_fixedPoints_iterate (chebMap p) n y.2⟩ :=
  bijConjugate_pow_eq hp hn hcard hα bijective_cosPiMap
    (semiconj_cosPiMap_sawtooth_chebMap p) y

/-- Existence of a bijection `B : FP((chebMap p)^[n]) ≃ F` satisfying `(B y)^p = B (chebMap p y)`
for any finite field `F` of cardinality `p ^ n` (`p` prime, `n ≥ 1`). -/
theorem exists_equiv_fixedPoints_chebMap (F : Type*) [Field F] [Fintype F]
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    ∃ B : Function.fixedPoints (chebMap p)^[n] ≃ F,
      ∀ y : Function.fixedPoints (chebMap p)^[n],
        (B y) ^ p = B ⟨chebMap p y.1, mapsTo_fixedPoints_iterate (chebMap p) n y.2⟩ :=
  exists_equiv_fixedPoints_of_semiconj F hp hn hcard bijective_cosPiMap
    (semiconj_cosPiMap_sawtooth_chebMap p)

/-- Specialization of `exists_equiv_fixedPoints_chebMap` to `GaloisField p n`. -/
theorem exists_equiv_fixedPoints_chebMap_galoisField
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    ∃ B : Function.fixedPoints (chebMap p)^[n] ≃ GaloisField p n,
      ∀ y : Function.fixedPoints (chebMap p)^[n],
        (B y) ^ p = B ⟨chebMap p y.1, mapsTo_fixedPoints_iterate (chebMap p) n y.2⟩ :=
  exists_equiv_fixedPoints_galoisField_of_semiconj hn bijective_cosPiMap
    (semiconj_cosPiMap_sawtooth_chebMap p)

/-! ### 5. Fixed Points of $T_p^n$ and Repaired Factorization of $T_{p^n}(X) - X$ -/

/-- For `p ≥ 2` and `n ≥ 1`, the fixed points `cos (π * x_j)` of `(chebMap p)^[n]` are strictly
decreasing in `j : Fin (p ^ n)`. -/
theorem strictAnti_cosPiMap_fixedPt {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    StrictAnti (fun j : Fin (p ^ n) ↦ cosPiMap (fixedPt hp hn j)) :=
  strictAnti_cosPiMap.comp_strictMono (fixedPt_strictMono hp hn)

/-- For `p ≥ 2` and `n ≥ 1`, the fixed-point set of `(chebMap p)^[n]` on `[-1, 1]` is the range of
`j ↦ cosPiMap (fixedPt hp hn j)`. -/
theorem fixedPoints_chebMap_iterate_eq_range {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    Function.fixedPoints (chebMap p)^[n] =
      Set.range (fun j : Fin (p ^ n) ↦ cosPiMap (fixedPt hp hn j)) := by
  have hconj := (semiconj_cosPiMap_sawtooth_chebMap p).iterate_right n
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := bijective_cosPiMap.surjective y
    have hx_fp : x ∈ Function.fixedPoints (sawtooth p)^[n] := by
      change (sawtooth p)^[n] x = x
      apply bijective_cosPiMap.injective
      rw [hconj x]
      exact hy
    rw [fixedPoints_sawtooth_iterate_eq_range hp hn] at hx_fp
    obtain ⟨j, rfl⟩ := hx_fp
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    change (chebMap p)^[n] (cosPiMap (fixedPt hp hn j)) = cosPiMap (fixedPt hp hn j)
    rw [← hconj (fixedPt hp hn j), isFixedPt_sawtooth_iterate_fixedPt hp hn j]

private lemma eval_prod_finset {ι : Type*} (s : Finset ι) (q : ι → ℝ[X]) (x : ℝ) :
    (∏ i ∈ s, q i).eval x = ∏ i ∈ s, (q i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => rw [Finset.prod_insert hat, eval_mul, ih, Finset.prod_insert hat]

private lemma prod_X_sub_C_dvd_of_isRoot {s : Finset ℝ} {P : ℝ[X]}
    (hroot : ∀ a ∈ s, P.IsRoot a) :
    (∏ a ∈ s, (X - C a)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    obtain ⟨K, hK⟩ := ih (fun b hb ↦ hroot b (Finset.mem_insert_of_mem hb))
    have ha : P.IsRoot a := hroot a (Finset.mem_insert_self a t)
    change P.eval a = 0 at ha
    rw [hK, eval_mul, eval_prod_finset] at ha
    have hprod_ne : (∏ b ∈ t, (X - C b).eval a) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro b hb
      simp only [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun hab ↦ hat (hab ▸ hb))
    have hKa : K.IsRoot a := (mul_eq_zero.mp ha).resolve_left hprod_ne
    obtain ⟨L, hL⟩ := dvd_iff_isRoot.mpr hKa
    refine ⟨L, ?_⟩
    rw [Finset.prod_insert hat, hK, hL]
    ring

/-- Unified factorization of $T_{p^n}(X)$ over $\mathbb{R}[X]$ in terms of the $p^n$ fixed points
$x_j$ of $g_p^n$ (`p ≥ 2`, `n ≥ 1`):
$$T_{p^n}(X) = X + 2^{p^n - 1} \prod_{j = 0}^{p^n - 1} (X - \cos(\pi x_j)).$$ -/
theorem chebyshev_T_pow_eq_X_add_prod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    T ℝ (p ^ n : ℕ) =
      X + C ((2 : ℝ) ^ (p ^ n - 1)) *
        ∏ j : Fin (p ^ n), (X - C (Real.cos (Real.pi * (fixedPt hp hn j : ℝ)))) := by
  classical
  set M := p ^ n
  have hM : 2 ≤ M := le_trans hp (Nat.le_self_pow (by omega) p)
  set P : ℝ[X] := T ℝ (M : ℕ) - X
  set r : Fin M → ℝ := fun j ↦ Real.cos (Real.pi * (fixedPt hp hn j : ℝ))
  have hr_inj : Function.Injective r := by
    intro i j hij
    exact (strictAnti_cosPiMap_fixedPt hp hn).injective (Subtype.ext hij)
  have hr_root : ∀ j : Fin M, P.IsRoot (r j) := by
    intro j
    have hfp : cosPiMap (fixedPt hp hn j) ∈ Function.fixedPoints (chebMap p)^[n] := by
      rw [fixedPoints_chebMap_iterate_eq_range hp hn]
      exact ⟨j, rfl⟩
    rw [chebMap_iterate] at hfp
    have heval : (T ℝ (M : ℕ)).eval (r j) = r j := congrArg Subtype.val hfp
    change (T ℝ (M : ℕ) - X).eval (r j) = 0
    simp [heval]
  let S : Finset ℝ := Finset.univ.image r
  have hdvd : (∏ a ∈ S, (X - C a)) ∣ P := by
    refine prod_X_sub_C_dvd_of_isRoot ?_
    intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    exact hr_root j
  have hprod_eq : (∏ a ∈ S, (X - C a)) = ∏ j : Fin M, (X - C (r j)) :=
    Finset.prod_image (fun i _ j _ hij ↦ hr_inj hij)
  rw [hprod_eq] at hdvd
  obtain ⟨K, hK⟩ := hdvd
  set Q : ℝ[X] := ∏ j : Fin M, (X - C (r j))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (r j))
  have hQ_deg : Q.natDegree = M := by
    rw [natDegree_prod_of_monic _ _ (fun j _ ↦ monic_X_sub_C (r j))]
    simp [M]
  have hT_deg : (T ℝ (M : ℕ)).degree = M := by
    simp [degree_T]
  have hT_ndeg : (T ℝ (M : ℕ)).natDegree = M := by
    simp [natDegree_T]
  have hX_lt : (X : ℝ[X]).degree < (T ℝ (M : ℕ)).degree := by
    rw [degree_X, hT_deg]
    exact_mod_cast (show 1 < M by omega)
  have hP_deg : P.degree = M := by
    dsimp [P]
    rw [degree_sub_eq_left_of_degree_lt hX_lt, hT_deg]
  have hP_ndeg : P.natDegree = M := by
    dsimp [P]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hT_ndeg]
    rw [natDegree_X, hT_ndeg]
    omega
  have hP_lc : P.leadingCoeff = (2 : ℝ) ^ (M - 1) := by
    dsimp [P]
    rw [leadingCoeff_sub_of_degree_lt hX_lt]
    simp [leadingCoeff_T]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hP_deg
    exact WithBot.bot_ne_coe hP_deg
  have hK_ne : K ≠ 0 := right_ne_zero_of_mul (hK ▸ hP_ne)
  have hK_ndeg : K.natDegree = 0 := by
    have hdeg_mul : P.natDegree = Q.natDegree + K.natDegree := by
      rw [hK, natDegree_mul hQ_monic.ne_zero hK_ne]
    omega
  have hK_eq : K = C ((2 : ℝ) ^ (M - 1)) := by
    have hc : K = C (K.coeff 0) := eq_C_of_natDegree_eq_zero hK_ndeg
    have hlc : P.leadingCoeff = Q.leadingCoeff * K.leadingCoeff := by
      rw [hK, leadingCoeff_mul]
    rw [hP_lc, hQ_monic.leadingCoeff, one_mul, hc, leadingCoeff_C] at hlc
    rw [hc, ← hlc]
  have hsub : T ℝ (M : ℕ) - X = C ((2 : ℝ) ^ (M - 1)) * Q := by
    change P = C ((2 : ℝ) ^ (M - 1)) * Q
    rw [hK, hK_eq, mul_comm]
  exact eq_add_of_sub_eq hsub |>.trans (add_comm _ _)

/-- Pointwise real evaluation form of `chebyshev_T_pow_eq_X_add_prod`. -/
theorem chebyshev_T_pow_eval_eq_add_prod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (T ℝ (p ^ n : ℕ)).eval x =
      x + (2 : ℝ) ^ (p ^ n - 1) *
        ∏ j : Fin (p ^ n), (x - Real.cos (Real.pi * (fixedPt hp hn j : ℝ))) := by
  rw [chebyshev_T_pow_eq_X_add_prod hp hn]
  simp [eval_prod_finset]

private lemma filter_even_range_eq_image (M : ℕ) :
    (Finset.range M).filter Even = (Finset.range ((M + 1) / 2)).image (fun k ↦ 2 * k) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hj, m, rfl⟩
    exact ⟨m, by omega, by ring⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by omega, ⟨k, by ring⟩⟩

private lemma filter_not_even_range_eq_image (M : ℕ) :
    (Finset.range M).filter (fun j ↦ ¬ Even j) =
      (Finset.range (M / 2)).image (fun k ↦ 2 * k + 1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hj, hnot⟩
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot
    exact ⟨m, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.not_even_iff_odd]
    exact ⟨k, rfl⟩

/-- Repaired even/odd grouped factorization of $T_{p^n}(X)$ over $\mathbb{R}[X]$ (`p ≥ 2`,
`n ≥ 1`):
$$T_{p^n}(X) = X + 2^{p^n - 1}
  \left(\prod_{k = 0}^{\lfloor (p^n + 1)/2 \rfloor - 1}
    \left(X - \cos\frac{2 k \pi}{p^n - 1}\right)\right)
  \left(\prod_{k = 0}^{\lfloor p^n / 2 \rfloor - 1}
    \left(X - \cos\frac{(2 k + 2) \pi}{p^n + 1}\right)\right).$$ -/
theorem chebyshev_T_pow_eq_X_add_even_odd_prod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    T ℝ (p ^ n : ℕ) =
      X + C ((2 : ℝ) ^ (p ^ n - 1)) *
        ((∏ k ∈ Finset.range ((p ^ n + 1) / 2),
            (X - C (Real.cos (2 * (k : ℝ) * Real.pi / ((p : ℝ) ^ n - 1))))) *
         (∏ k ∈ Finset.range (p ^ n / 2),
            (X - C (Real.cos ((2 * (k : ℝ) + 2) * Real.pi / ((p : ℝ) ^ n + 1)))))) := by
  classical
  rw [chebyshev_T_pow_eq_X_add_prod hp hn]
  congr 2
  let g : ℕ → ℝ[X] := fun j ↦
    if Even j then X - C (Real.cos ((j : ℝ) * Real.pi / ((p : ℝ) ^ n - 1)))
    else X - C (Real.cos (((j : ℝ) + 1) * Real.pi / ((p : ℝ) ^ n + 1)))
  have hfin : (∏ j : Fin (p ^ n), (X - C (Real.cos (Real.pi * (fixedPt hp hn j : ℝ))))) =
      ∏ j ∈ Finset.range (p ^ n), g j := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fixedPt_val hp hn j]
    dsimp [g]
    split_ifs <;> congr 2 <;> ring_nf
  rw [hfin, ← Finset.prod_filter_mul_prod_filter_not (Finset.range (p ^ n)) Even,
    filter_even_range_eq_image (p ^ n), filter_not_even_range_eq_image (p ^ n),
    Finset.prod_image (fun a _ b _ hab ↦ by omega),
    Finset.prod_image (fun a _ b _ hab ↦ by omega)]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hev : Even (2 * k) := ⟨k, by ring⟩
    dsimp [g]
    simp only [hev, ↓reduceIte]
    push_cast
    rfl
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    dsimp [g]
    simp only [hnot, ↓reduceIte]
    congr 3
    push_cast
    ring

/-- Pointwise real evaluation form of `chebyshev_T_pow_eq_X_add_even_odd_prod`. -/
theorem chebyshev_T_pow_eval_eq_add_even_odd_prod {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    (x : ℝ) :
    (T ℝ (p ^ n : ℕ)).eval x =
      x + (2 : ℝ) ^ (p ^ n - 1) *
        ((∏ k ∈ Finset.range ((p ^ n + 1) / 2),
            (x - Real.cos (2 * (k : ℝ) * Real.pi / ((p : ℝ) ^ n - 1)))) *
         (∏ k ∈ Finset.range (p ^ n / 2),
            (x - Real.cos ((2 * (k : ℝ) + 2) * Real.pi / ((p : ℝ) ^ n + 1))))) := by
  rw [chebyshev_T_pow_eq_X_add_even_odd_prod hp hn]
  simp [eval_prod_finset]

/-- Single paired-product factorization of $T_{2^n}(X)$ over $\mathbb{R}[X]$ for $p = 2$ and
$n \ge 1$, where both the even and odd index ranges have length $2^{n - 1}$. -/
theorem chebyshev_T_two_pow_eq_X_add_prod {n : ℕ} (hn : 1 ≤ n) :
    T ℝ (2 ^ n : ℕ) =
      X + C ((2 : ℝ) ^ (2 ^ n - 1)) *
        ∏ k ∈ Finset.range (2 ^ (n - 1)),
          ((X - C (Real.cos (2 * (k : ℝ) * Real.pi / ((2 : ℝ) ^ n - 1)))) *
           (X - C (Real.cos ((2 * (k : ℝ) + 2) * Real.pi / ((2 : ℝ) ^ n + 1))))) := by
  rw [chebyshev_T_pow_eq_X_add_even_odd_prod (le_refl 2) hn]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hr1 : (2 ^ n + 1) / 2 = 2 ^ (n - 1) := by omega
  have hr2 : 2 ^ n / 2 = 2 ^ (n - 1) := by omega
  rw [hr1, hr2, Finset.prod_mul_distrib]
  norm_num

/-- Pointwise real evaluation form of `chebyshev_T_two_pow_eq_X_add_prod`. -/
theorem chebyshev_T_two_pow_eval_eq_add_prod {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (T ℝ (2 ^ n : ℕ)).eval x =
      x + (2 : ℝ) ^ (2 ^ n - 1) *
        ∏ k ∈ Finset.range (2 ^ (n - 1)),
          ((x - Real.cos (2 * (k : ℝ) * Real.pi / ((2 : ℝ) ^ n - 1))) *
           (x - Real.cos ((2 * (k : ℝ) + 2) * Real.pi / ((2 : ℝ) ^ n + 1)))) := by
  rw [chebyshev_T_two_pow_eq_X_add_prod hn]
  simp [eval_prod_finset]

end Papers.arxiv_2111_13745
