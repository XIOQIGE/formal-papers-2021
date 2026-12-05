module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cantor Real Base Values, Representations, and Alternate Regroupings

The real and extended-real `β`-value maps, `β`-representations, finite prefix values, shift and
prepend relations, and periodic/alternate regrouping identities, following Émilie Charlier and Célia
Cisternino, *Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.realVal`, `HasRealVal`, `val`, `IsRep`, `finVal`,
  `ennrealVal`: the real and extended-real `β`-value maps on real sequences, infinite words over
  `ℕ`, and finite words.
* `CantorRealBase.hasRealVal_shift_iff`, `isRep_iff_shift`, `isRep_prependWord`,
  `finVal_le_val_of_isRep`, `finVal_lt_val_of_isRep_of_pos`: prefix splitting, shifting, and
  prepending formulas.
* `CantorRealBase.IsAlternate.hasRealVal_div_mod`, `CantorRealBase.IsAlternate.hasRealVal_grouped`,
  `CantorRealBase.IsAlternate.isRep_periodicWord`: Euclidean-division regroupings and periodic-word
  `β`-representations in alternate bases.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Section `` (Eq. ``):
  `realVal`, `HasRealVal`, `val`, `IsRep`, `finVal`, `ennrealVal`, `isRep_prependWord`.
* Section `` intro (Eq. ``):
  `IsAlternate.hasRealVal_div_mod`, `IsAlternate.hasRealVal_grouped`,
  `IsAlternate.isRep_periodicWord`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### The `β`-value map and `β`-representations -/

/-- The `β`-value `∑' n, a n / ∏_{i=0}^n β_i` of a sequence `a : ℕ → ℝ` in a Cantor real base
`β`. -/
noncomputable def realVal (β : CantorRealBase) (a : ℕ → ℝ) : ℝ :=
  ∑' n, a n / β.partialProd (n + 1)

/-- Definitional expansion of `realVal`. -/
theorem realVal_def (β : CantorRealBase) (a : ℕ → ℝ) :
    β.realVal a = ∑' n, a n / β.partialProd (n + 1) := by rfl

/-- Predicate stating that the series `∑_{n=0}^∞ a_n / ∏_{i=0}^n β_i` converges to `x`. -/
def HasRealVal (β : CantorRealBase) (a : ℕ → ℝ) (x : ℝ) : Prop :=
  HasSum (fun n ↦ a n / β.partialProd (n + 1)) x

/-- Definitional expansion of `HasRealVal`. -/
theorem hasRealVal_def (β : CantorRealBase) (a : ℕ → ℝ) (x : ℝ) :
    β.HasRealVal a x = HasSum (fun n ↦ a n / β.partialProd (n + 1)) x := by rfl

@[simp, grind =]
theorem hasRealVal_iff (β : CantorRealBase) (a : ℕ → ℝ) (x : ℝ) :
    β.HasRealVal a x ↔ HasSum (fun n ↦ a n / β.partialProd (n + 1)) x := by rfl

/-- The `β`-value `∑' n, (a n : ℝ) / ∏_{i=0}^n β_i` of a word `a : ℕ → ℕ`. -/
noncomputable def val (β : CantorRealBase) (a : ℕ → ℕ) : ℝ :=
  β.realVal (fun n ↦ (a n : ℝ))

/-- Definitional expansion of `val`. -/
theorem val_def (β : CantorRealBase) (a : ℕ → ℕ) :
    β.val a = β.realVal (fun n ↦ (a n : ℝ)) := by rfl

/-- `a : ℕ → ℕ` is a `β`-representation of `x : ℝ` if the series
`∑_{n=0}^∞ a_n / ∏_{i=0}^n β_i` converges to `x`. -/
def IsRep (β : CantorRealBase) (a : ℕ → ℕ) (x : ℝ) : Prop :=
  HasSum (fun n ↦ (a n : ℝ) / β.partialProd (n + 1)) x

/-- Definitional expansion of `IsRep`. -/
theorem isRep_def (β : CantorRealBase) (a : ℕ → ℕ) (x : ℝ) :
    β.IsRep a x = HasSum (fun n ↦ (a n : ℝ) / β.partialProd (n + 1)) x := by rfl

@[simp, grind =]
theorem isRep_iff (β : CantorRealBase) (a : ℕ → ℕ) (x : ℝ) :
    β.IsRep a x ↔ HasSum (fun n ↦ (a n : ℝ) / β.partialProd (n + 1)) x := by rfl

/-- The `β`-value of a finite word `w : List ℕ`. -/
noncomputable def finVal (β : CantorRealBase) (w : List ℕ) : ℝ :=
  ∑ i : Fin w.length, (w[i] : ℝ) / β.partialProd (i.1 + 1)

/-- Definitional expansion of `finVal`. -/
theorem finVal_def (β : CantorRealBase) (w : List ℕ) :
    β.finVal w = ∑ i : Fin w.length, (w[i] : ℝ) / β.partialProd (i.1 + 1) := by rfl

@[simp] theorem finVal_nil (β : CantorRealBase) : β.finVal [] = 0 := by simp [finVal]

@[simp] theorem finVal_singleton (β : CantorRealBase) (d : ℕ) :
    β.finVal [d] = (d : ℝ) / β 0 := by
  simp [finVal]

theorem finVal_cons (β : CantorRealBase) (d : ℕ) (w : List ℕ) :
    β.finVal (d :: w) = (d : ℝ) / β 0 + (β.shift 1).finVal w / β 0 := by
  simp only [finVal, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, zero_add,
    partialProd_one, Fin.val_succ, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : β.partialProd (i.1 + 1 + 1) = β 0 * (β.shift 1).partialProd (i.1 + 1) := by
    have := β.partialProd_add 1 (i.1 + 1)
    rw [partialProd_one] at this
    rwa [show 1 + (i.1 + 1) = i.1 + 1 + 1 by omega] at this
  rw [hprod, div_div, mul_comm]
  rfl

theorem finVal_append (β : CantorRealBase) (u v : List ℕ) :
    β.finVal (u ++ v) = β.finVal u + (β.shift u.length).finVal v / β.partialProd u.length := by
  induction u generalizing β with
  | nil => simp
  | cons d u ih =>
    simp only [List.cons_append, List.length_cons, finVal_cons, ih (β.shift 1), shift_shift]
    have hprod : β.partialProd (u.length + 1) = β 0 * (β.shift 1).partialProd u.length := by
      have := β.partialProd_add 1 u.length
      rw [partialProd_one] at this
      rwa [Nat.add_comm] at this
    rw [hprod, show 1 + u.length = u.length + 1 by omega]
    field_simp [β.ne_zero 0, (β.shift 1).partialProd_ne_zero u.length]
    ring

theorem finVal_ofFn_eq_sum_range (β : CantorRealBase) (a : ℕ → ℕ) (k : ℕ) :
    β.finVal (List.ofFn fun i : Fin k ↦ a i) =
      ∑ i ∈ range k, (a i : ℝ) / β.partialProd (i + 1) := by
  rw [finVal_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (finCongr (List.length_ofFn (f := fun i : Fin k ↦ a i)))
    (fun _ ↦ by simp) fun i _ ↦ ?_
  simp

/-- Every zero-padded finite word is a `β`-representation of its `finVal`. -/
theorem isRep_padZero (β : CantorRealBase) (w : List ℕ) :
    β.IsRep (padZero w) (β.finVal w) := by
  rw [isRep_iff]
  have hsum : ∑ i ∈ range w.length, (padZero w i : ℝ) / β.partialProd (i + 1) = β.finVal w := by
    rw [finVal_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [padZero_apply_of_lt i.2]
    rfl
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  have hle : w.length ≤ i := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi)
  simp [padZero_apply_of_le hle]

/-- The `β`-value of a zero-padded finite word equals its finite value `finVal`. -/
@[simp]
theorem val_padZero_eq_finVal (β : CantorRealBase) (w : List ℕ) :
    β.val (padZero w) = β.finVal w :=
  (β.isRep_padZero w).tsum_eq

theorem HasRealVal.realVal_eq {β : CantorRealBase} {a : ℕ → ℝ} {x : ℝ}
    (h : β.HasRealVal a x) : β.realVal a = x := HasSum.tsum_eq h

theorem HasRealVal.summable {β : CantorRealBase} {a : ℕ → ℝ} {x : ℝ}
    (h : β.HasRealVal a x) : Summable (fun n ↦ a n / β.partialProd (n + 1)) := HasSum.summable h

theorem HasRealVal.nonneg {β : CantorRealBase} {a : ℕ → ℝ} {x : ℝ}
    (ha : ∀ n, 0 ≤ a n) (h : β.HasRealVal a x) : 0 ≤ x :=
  HasSum.nonneg (fun n ↦ div_nonneg (ha n) (β.partialProd_pos (n + 1)).le) h

theorem realVal_nonneg (β : CantorRealBase) {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    0 ≤ β.realVal a :=
  tsum_nonneg fun n ↦ div_nonneg (ha n) (β.partialProd_pos (n + 1)).le

theorem val_nonneg (β : CantorRealBase) (a : ℕ → ℕ) : 0 ≤ β.val a :=
  β.realVal_nonneg fun _ ↦ Nat.cast_nonneg _

theorem IsRep.val_eq {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) :
    β.val a = x := HasSum.tsum_eq h

theorem IsRep.summable {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) :
    Summable (fun n ↦ (a n : ℝ) / β.partialProd (n + 1)) := HasSum.summable h

theorem IsRep.nonneg {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) : 0 ≤ x :=
  HasSum.nonneg (fun n ↦ div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos (n + 1)).le) h

theorem isRep_val {β : CantorRealBase} {a : ℕ → ℕ}
    (h : Summable (fun n ↦ (a n : ℝ) / β.partialProd (n + 1))) : β.IsRep a (β.val a) := h.hasSum

theorem isRep_summable {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) :
    Summable (fun n ↦ (a n : ℝ) / β.partialProd (n + 1)) := h.summable

theorem isRep_nonneg {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) :
    0 ≤ x := h.nonneg

theorem realVal_const (b : ℝ) (hb : 1 < b) (a : ℕ → ℝ) :
    (const b hb).realVal a = ∑' n, a n / b ^ (n + 1) := by simp only [realVal, partialProd_const]

/-- Monotonicity of `realVal` for summable sequences. -/
theorem realVal_mono_of_summable {β : CantorRealBase} {a₁ a₂ : ℕ → ℝ}
    (h₁ : Summable (fun n ↦ a₁ n / β.partialProd (n + 1)))
    (h₂ : Summable (fun n ↦ a₂ n / β.partialProd (n + 1)))
    (hle : ∀ n, a₁ n ≤ a₂ n) : β.realVal a₁ ≤ β.realVal a₂ :=
  h₁.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right (hle n) (β.partialProd_pos (n + 1)).le) h₂

/-- Monotonicity of `IsRep` values under pointwise inequality of digits. -/
theorem isRep_le_of_le {β : CantorRealBase} {a₁ a₂ : ℕ → ℕ} {x₁ x₂ : ℝ}
    (h₁ : β.IsRep a₁ x₁) (h₂ : β.IsRep a₂ x₂) (hle : ∀ n, a₁ n ≤ a₂ n) : x₁ ≤ x₂ := by
  rw [← h₁.val_eq, ← h₂.val_eq]
  exact realVal_mono_of_summable h₁.summable h₂.summable fun n ↦ Nat.cast_le.2 (hle n)

/-- Shifting relation for `HasRealVal`: `a` has `β`-value `x` iff `shift k a` has
`β.shift k`-value `β.partialProd k * (x - ∑_{i < k} a_i / ∏_{j=0}^i β_j)`. -/
theorem hasRealVal_shift_iff (β : CantorRealBase) (a : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    (β.shift k).HasRealVal (SymbolicDynamics.FullShift.shift k a)
      (β.partialProd k * (x - ∑ i ∈ range k, a i / β.partialProd (i + 1))) ↔
    β.HasRealVal a x := by
  rw [hasRealVal_iff, hasRealVal_iff]
  let f : ℕ → ℝ := fun n ↦ a n / β.partialProd (n + 1)
  have hterm : (fun n ↦ SymbolicDynamics.FullShift.shift k a n /
      (β.shift k).partialProd (n + 1)) =
      fun n ↦ β.partialProd k * f (n + k) := by
    ext n
    simp only [SymbolicDynamics.FullShift.shift_apply, f]
    have hprod : β.partialProd (n + k + 1) =
        β.partialProd k * (β.shift k).partialProd (n + 1) := by
      have := β.partialProd_add k (n + 1)
      rwa [show k + (n + 1) = n + k + 1 by omega] at this
    rw [Nat.add_comm k n, hprod]
    field_simp [β.partialProd_ne_zero k, (β.shift k).partialProd_ne_zero (n + 1)]
  rw [hterm]
  have hmul : HasSum (fun n ↦ β.partialProd k * f (n + k))
      (β.partialProd k * (x - ∑ i ∈ range k, f i)) ↔
      HasSum (fun n ↦ f (n + k)) (x - ∑ i ∈ range k, f i) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.mul_left (β.partialProd k)⟩
    have h' := h.mul_left (β.partialProd k)⁻¹
    simpa only [inv_mul_cancel_left₀ (β.partialProd_ne_zero k)] using h'
  exact hmul.trans (hasSum_nat_add_iff' (f := f) k)

/-- Splitting a convergent `realVal` into its first `k` terms and the shifted tail. -/
theorem realVal_eq_fin_add_shift {β : CantorRealBase} {a : ℕ → ℝ}
    (hs : Summable (fun n ↦ a n / β.partialProd (n + 1))) (k : ℕ) :
    β.realVal a = (∑ i ∈ range k, a i / β.partialProd (i + 1)) +
      (β.shift k).realVal (SymbolicDynamics.FullShift.shift k a) / β.partialProd k := by
  have hsh := (β.hasRealVal_shift_iff a (β.realVal a) k).2 hs.hasSum
  rw [hsh.realVal_eq, mul_div_cancel_left₀ _ (β.partialProd_ne_zero k), add_sub_cancel]

/-- Splitting a convergent `val` into its first `k` digits and the shifted tail. -/
theorem val_eq_fin_add_shift {β : CantorRealBase} {a : ℕ → ℕ}
    (hs : Summable (fun n ↦ (a n : ℝ) / β.partialProd (n + 1))) (k : ℕ) :
    β.val a = β.finVal (List.ofFn fun i : Fin k ↦ a i) +
      (β.shift k).val (SymbolicDynamics.FullShift.shift k a) / β.partialProd k := by
  rw [val_def, β.realVal_eq_fin_add_shift hs k, finVal_ofFn_eq_sum_range]
  rfl

/-- Shifting equivalence for `IsRep`. -/
theorem isRep_iff_shift (β : CantorRealBase) (a : ℕ → ℕ) (x : ℝ) (k : ℕ) :
    β.IsRep a x ↔
      (β.shift k).IsRep (SymbolicDynamics.FullShift.shift k a)
        (β.partialProd k * (x - β.finVal (List.ofFn fun i : Fin k ↦ a i))) := by
  rw [finVal_ofFn_eq_sum_range]
  exact (β.hasRealVal_shift_iff (fun n ↦ (a n : ℝ)) x k).symm

/-- If `a` is a `β`-representation of `x`, then `shift k a` is a `(β.shift k)`-representation of
`β.partialProd k * (x - finVal (prefix_k a))`. -/
theorem isRep_shift_of_isRep {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ}
    (h : β.IsRep a x) (k : ℕ) :
    (β.shift k).IsRep (SymbolicDynamics.FullShift.shift k a)
      (β.partialProd k * (x - β.finVal (List.ofFn fun i : Fin k ↦ a i))) :=
  (β.isRep_iff_shift a x k).1 h

/-- Every finite prefix value is at most the total represented value. -/
theorem finVal_le_val_of_isRep {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ}
    (h : β.IsRep a x) (k : ℕ) :
    β.finVal (List.ofFn fun i : Fin k ↦ a i) ≤ x := by
  rw [finVal_ofFn_eq_sum_range]
  exact sum_le_hasSum (range k) (fun n _ ↦ div_nonneg (Nat.cast_nonneg _)
    (β.partialProd_pos (n + 1)).le) h

/-- If a `β`-representation has a strictly positive digit at index `m ≥ k`, then the `k`-th prefix
value is strictly less than `x`. -/
theorem finVal_lt_val_of_isRep_of_pos {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ}
    (h : β.IsRep a x) {k m : ℕ} (hkm : k ≤ m) (hm : 0 < a m) :
    β.finVal (List.ofFn fun i : Fin k ↦ a i) < x := by
  have hsh := β.isRep_shift_of_isRep h k
  have hpos_term : 0 < ((SymbolicDynamics.FullShift.shift k a (m - k) : ℕ) : ℝ) /
      (β.shift k).partialProd (m - k + 1) := by
    simp only [SymbolicDynamics.FullShift.shift_apply, Nat.add_sub_cancel' hkm]
    exact div_pos (Nat.cast_pos.2 hm) ((β.shift k).partialProd_pos _)
  have hle_tail : ((SymbolicDynamics.FullShift.shift k a (m - k) : ℕ) : ℝ) /
      (β.shift k).partialProd (m - k + 1) ≤
      β.partialProd k * (x - β.finVal (List.ofFn fun i : Fin k ↦ a i)) :=
    le_hasSum hsh (m - k) fun _ _ ↦ div_nonneg (Nat.cast_nonneg _)
      ((β.shift k).partialProd_pos _).le
  have hmul_pos : 0 < β.partialProd k * (x - β.finVal (List.ofFn fun i : Fin k ↦ a i)) :=
    hpos_term.trans_le hle_tail
  have hdiff_pos : 0 < x - β.finVal (List.ofFn fun i : Fin k ↦ a i) :=
    pos_of_mul_pos_right hmul_pos (β.partialProd_pos k).le
  linarith

/-- Prepending a finite word `u` to `b` gives a `β`-representation of
`β.finVal u + x / β.partialProd u.length` iff `b` is a `(β.shift u.length)`-representation
of `x`. -/
theorem isRep_prependWord (β : CantorRealBase) (u : List ℕ) (b : ℕ → ℕ) (x : ℝ) :
    β.IsRep (PiNat.prependWord u b) (β.finVal u + x / β.partialProd u.length) ↔
      (β.shift u.length).IsRep b x := by
  rw [β.isRep_iff_shift _ _ u.length]
  have hsh : SymbolicDynamics.FullShift.shift u.length (PiNat.prependWord u b) = b := by
    ext n; simp [SymbolicDynamics.FullShift.shift_apply]
  have hpre : (List.ofFn fun i : Fin u.length ↦ PiNat.prependWord u b i) = u :=
    List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp [PiNat.prependWord_apply_of_lt hi₂]
  rw [hsh, hpre, add_sub_cancel_left, mul_div_cancel₀ x (β.partialProd_ne_zero u.length)]

/-- Extended-real `β`-value `∑' n, ENNReal.ofReal ((a n : ℝ) / β.partialProd (n + 1))` of an
infinite word `a : ℕ → ℕ`, avoiding real `tsum` junk values on divergent series. -/
noncomputable def ennrealVal (β : CantorRealBase) (a : ℕ → ℕ) : ENNReal :=
  ∑' n, ENNReal.ofReal ((a n : ℝ) / β.partialProd (n + 1))

/-- Definitional expansion of `ennrealVal`. -/
theorem ennrealVal_def (β : CantorRealBase) (a : ℕ → ℕ) :
    β.ennrealVal a = ∑' n, ENNReal.ofReal ((a n : ℝ) / β.partialProd (n + 1)) := by rfl

/-- If `a` is a `β`-representation of `x`, then `β.ennrealVal a = ENNReal.ofReal x`. -/
theorem IsRep.ennrealVal_eq {β : CantorRealBase} {a : ℕ → ℕ} {x : ℝ} (h : β.IsRep a x) :
    β.ennrealVal a = ENNReal.ofReal x := by
  rw [ennrealVal_def, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos _).le) h.summable, h.tsum_eq]

/-- The extended-real `β`-value equals the supremum of the finite prefix values. -/
theorem ennrealVal_eq_iSup_finVal (β : CantorRealBase) (a : ℕ → ℕ) :
    β.ennrealVal a =
      ⨆ k : ℕ, ENNReal.ofReal (β.finVal (List.ofFn fun i : Fin k ↦ a i)) := by
  rw [ennrealVal_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun k ↦ ?_
  rw [β.finVal_ofFn_eq_sum_range a k, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos _).le]

/-- The extended-real `β`-value of a zero-padded finite word is `ENNReal.ofReal (β.finVal w)`. -/
@[simp]
theorem ennrealVal_padZero (β : CantorRealBase) (w : List ℕ) :
    β.ennrealVal (padZero w) = ENNReal.ofReal (β.finVal w) :=
  (β.isRep_padZero w).ennrealVal_eq

/-- Monotonicity of `ennrealVal` under pointwise digit inequality. -/
theorem ennrealVal_mono {β : CantorRealBase} {a₁ a₂ : ℕ → ℕ} (hle : ∀ n, a₁ n ≤ a₂ n) :
    β.ennrealVal a₁ ≤ β.ennrealVal a₂ :=
  tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal <|
    div_le_div_of_nonneg_right (Nat.cast_le.2 (hle n)) (β.partialProd_pos _).le

/-- `β.ennrealVal a < ⊤` iff `a` is a `β`-representation of some real number. -/
theorem ennrealVal_lt_top_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.ennrealVal a < ⊤ ↔ ∃ x : ℝ, β.IsRep a x := by
  refine ⟨fun hlt ↦ ?_, fun ⟨x, hx⟩ ↦ hx.ennrealVal_eq ▸ ENNReal.ofReal_lt_top⟩
  have hnn : ∀ n, 0 ≤ (a n : ℝ) / β.partialProd (n + 1) := fun n ↦
    div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos _).le
  have hbdd : ∀ k, ∑ i ∈ range k, (a i : ℝ) / β.partialProd (i + 1) ≤
      (β.ennrealVal a).toReal := fun k ↦ by
    have hle : ENNReal.ofReal (∑ i ∈ range k, (a i : ℝ) / β.partialProd (i + 1)) ≤
        β.ennrealVal a := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i, ennrealVal_def]
      exact sum_le_tsum (range k)
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hnn i)]
    exact ENNReal.toReal_mono hlt.ne hle
  exact ⟨β.val a, β.isRep_val (summable_of_sum_range_le hnn hbdd)⟩

/-- `β.ennrealVal a = 1` iff `a` is a `β`-representation of `1`. -/
theorem ennrealVal_eq_one_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.ennrealVal a = 1 ↔ β.IsRep a 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.ennrealVal_eq⟩
  obtain ⟨x, hx⟩ := ennrealVal_lt_top_iff.1 (h ▸ ENNReal.one_lt_top)
  have hx1 : x = 1 := by
    have := congrArg ENNReal.toReal (hx.ennrealVal_eq.symm.trans h)
    simpa [ENNReal.toReal_ofReal hx.nonneg] using this
  exact hx1 ▸ hx

/-- `β.ennrealVal a < 1` iff `a` is a `β`-representation of some `x < 1`. -/
theorem ennrealVal_lt_one_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.ennrealVal a < 1 ↔ ∃ x < 1, β.IsRep a x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx1, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ennrealVal_lt_top_iff.1 (h.trans ENNReal.one_lt_top)
    rw [hx.ennrealVal_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h
    exact ⟨x, h, hx⟩
  · rw [hx.ennrealVal_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hx1

/-- `β.ennrealVal a ≤ 1` iff `a` is a `β`-representation of some `x ≤ 1`. -/
theorem ennrealVal_le_one_iff {β : CantorRealBase} {a : ℕ → ℕ} :
    β.ennrealVal a ≤ 1 ↔ ∃ x ≤ 1, β.IsRep a x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx1, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ennrealVal_lt_top_iff.1 (h.trans_lt ENNReal.one_lt_top)
    rw [hx.ennrealVal_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
    exact ⟨x, h, hx⟩
  · rw [hx.ennrealVal_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx1

/-- For a `p`-alternate base `β`, `β.HasRealVal a x` holds iff the series with Euclidean-factored
denominators `a n / (β.partialProd p ^ (n / p) * β.partialProd (n % p + 1))` has sum `x`. -/
theorem IsAlternate.hasRealVal_div_mod {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (a : ℕ → ℝ) (x : ℝ) :
    β.HasRealVal a x ↔
      HasSum (fun n : ℕ ↦ a n / (β.partialProd p ^ (n / p) * β.partialProd (n % p + 1))) x := by
  have hfun : (fun n : ℕ ↦ a n / β.partialProd (n + 1)) =
      fun n : ℕ ↦ a n / (β.partialProd p ^ (n / p) * β.partialProd (n % p + 1)) :=
    funext fun n ↦ by rw [hβ.partialProd_div_mod]
  rw [hasRealVal_iff, hfun]

/-- For a `p`-alternate base `β` and a nonnegative sequence `a`, `β.HasRealVal a x` holds iff the
regrouped series `∑_{m=0}^∞ (∏_{i=0}^{p-1} β_i)⁻¹ ^ m * ∑_{j=0}^{p-1} a_{pm+j} / ∏_{i=0}^j β_i`
has sum `x`. -/
theorem IsAlternate.hasRealVal_grouped {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (x : ℝ) :
    β.HasRealVal a x ↔
      HasSum (fun m : ℕ ↦ (β.partialProd p ^ m)⁻¹ *
        ∑ j ∈ range p, a (p * m + j) / β.partialProd (j + 1)) x := by
  have hnonneg_a : ∀ n, 0 ≤ a n / β.partialProd (n + 1) := fun n ↦
    div_nonneg (ha n) (β.partialProd_pos (n + 1)).le
  have hnonneg_g : ∀ m, 0 ≤ (β.partialProd p ^ m)⁻¹ *
      ∑ j ∈ range p, a (p * m + j) / β.partialProd (j + 1) := fun m ↦
    mul_nonneg (inv_nonneg.2 (pow_nonneg (β.partialProd_pos p).le m))
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (ha _) (β.partialProd_pos _).le)
  have hblock : ∀ M : ℕ, ∑ m ∈ range M, ((β.partialProd p ^ m)⁻¹ *
      ∑ j ∈ range p, a (p * m + j) / β.partialProd (j + 1)) =
      ∑ n ∈ range (p * M), a n / β.partialProd (n + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hβ.partialProd_mul_add_succ M j, inv_mul_eq_div, div_div,
        mul_comm (β.partialProd (j + 1))]
  rw [hasRealVal_iff, hasSum_iff_tendsto_nat_of_nonneg hnonneg_a,
    hasSum_iff_tendsto_nat_of_nonneg hnonneg_g]
  simp_rw [hblock]
  refine ⟨fun ht ↦ ht.comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ h ↦ Nat.mul_le_mul_left p h) fun N ↦ ⟨N, Nat.le_mul_of_pos_left N hβ.pos⟩),
    fun ht ↦ ?_⟩
  have hmono : Monotone (fun N ↦ ∑ n ∈ range N, a n / β.partialProd (n + 1)) :=
    fun _ _ hN ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      fun i _ _ ↦ hnonneg_a i
  have hdiv_tendsto : Tendsto (fun N ↦ N / p) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.div_le_div_right h)
      fun M ↦ ⟨p * M, by simp [Nat.mul_div_right _ hβ.pos]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht.comp hdiv_tendsto)
    (ht.comp ((tendsto_add_atTop_nat 1).comp hdiv_tendsto))
    (Eventually.of_forall fun N ↦ hmono (Nat.mul_div_le N p))
    (Eventually.of_forall fun N ↦ hmono (Nat.lt_mul_div_succ N hβ.pos).le)

/-- In a `p`-alternate base `β`, a periodic word `w^ω` whose period length is divisible by `p`
is a `β`-representation of `β.finVal w * β.partialProd w.length / (β.partialProd w.length - 1)`. -/
theorem IsAlternate.isRep_periodicWord {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {w : List ℕ} (hw : w ≠ []) (hdvd : p ∣ w.length) :
    β.IsRep (List.periodicWord w hw)
      (β.finVal w * β.partialProd w.length / (β.partialProd w.length - 1)) := by
  have hq : 0 < w.length := List.length_pos_iff.2 hw
  have hβq : β.IsAlternate w.length := hβ.of_dvd hdvd hq
  rw [isRep_iff, ← hasRealVal_iff, hβq.hasRealVal_grouped (fun _ ↦ Nat.cast_nonneg _)]
  have hsum_w : ∀ m : ℕ, ∑ j ∈ range w.length,
      ((List.periodicWord w hw (w.length * m + j) : ℕ) : ℝ) / β.partialProd (j + 1) =
      β.finVal w := fun m ↦ by
    rw [← β.finVal_ofFn_eq_sum_range
      (fun j ↦ List.periodicWord w hw (w.length * m + j)) w.length]
    congr 1
    exact List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ by
      simp [List.periodicWord_def, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj₂]
  simp_rw [hsum_w, ← inv_pow]
  have hP1 : 1 < β.partialProd w.length := β.one_lt_partialProd hq
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.2 (β.partialProd_pos _).le)
    (inv_lt_one_of_one_lt₀ hP1)).mul_right (β.finVal w)
  convert hgeom using 1
  have hne1 : β.partialProd w.length ≠ 0 := β.partialProd_ne_zero _
  have hne2 : β.partialProd w.length - 1 ≠ 0 := sub_ne_zero.2 hP1.ne'
  have hne3 : 1 - (β.partialProd w.length)⁻¹ ≠ 0 :=
    sub_ne_zero.2 (inv_lt_one_of_one_lt₀ hP1).ne'
  field_simp [hne1, hne2, hne3]

end CantorRealBase

end Papers.arxiv_2102_07722
