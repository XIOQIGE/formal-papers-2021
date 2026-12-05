module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.Disintegration
public import Papers.arxiv_2101_00608.FibreMixing
public import Papers.arxiv_2101_00608.RelativeGMeasures

import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Fibre Splicing, Potential Weights, Averaging Operators, and Equilibrium States

This module formalizes the first part of Section 4.2 (`main.tex`, lines 678–697) of S. Berghout
and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`), providing the fibre splicing, backward prefix weights,
averaging operators $P_n^y$, and fibre equilibrium state predicate used in `YooHarris.lean`.

## Main declarations

1. **Fibre splicing & backward prefix weights (`§4.2`, `\eqref{potGN}`)**:
   `Dynamics.fiberSplice`, `Dynamics.fiberPrefixWeight`,
   `Dynamics.sum_fiberPrefixWeight_eq_one`, `Dynamics.fiberPartitionFn`.
2. **Fibre potential weights & averaging operators (`§4.2`, lines 689–697)**:
   `Dynamics.fiberPotentialWeight`, `Dynamics.fiberAveragingOp`,
   `Dynamics.fiberAveragingOp_one`, `Dynamics.continuous_fiberAveragingOp`,
   `Dynamics.continuous_fiberAveragingOp_factorMap`, `Dynamics.fiberAveragingOp_succ_eq_sum`,
   `Dynamics.fiberAveragingOp_comp_of_le`.
3. **Fibre equilibrium states (`§4.2`, lines 693–697)**:
   `Dynamics.IsFibreEquilibriumState`.

## Source correspondence

- `§4.2` (`main.tex`, lines 678–697): `Dynamics.fiberPartitionFn`,
  `Dynamics.fiberPotentialWeight`, `Dynamics.fiberAveragingOp`, `Dynamics.IsFibreEquilibriumState`.

## Formalization notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Fibre Splicing, Potential Weights, Averaging Operators, and Equilibrium States -/

section FibreAveraging

section SplicingAndWeights
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- Splice a finite prefix `a : Fin (n + 1) → A` onto the tail of `x : OneSidedMarkovSpace T`
from index `n + 1` onwards when admissible, defaulting to `x` otherwise. -/
@[expose] noncomputable def fiberSplice (n : ℕ) (a : Fin (n + 1) → A)
    (x : OneSidedMarkovSpace T) : OneSidedMarkovSpace T := by
  classical
  exact if h : IsMarkovWord T a ∧ T (a (Fin.last n)) (x.1 (n + 1)) then
    ⟨fun k ↦ if hk : k ≤ n then a ⟨k, Nat.lt_succ_of_le hk⟩ else x.1 k, fun k ↦ by
      dsimp only
      by_cases hk : k + 1 ≤ n
      · rw [dite_eq_left (by omega), dite_eq_left hk]
        exact h.1 ⟨k, by omega⟩
      · by_cases hkn : k ≤ n
        · have hkeq : k = n := by omega
          subst hkeq
          rw [dite_eq_left le_rfl, dite_eq_right hk]
          exact h.2
        · rw [dite_eq_right hkn, dite_eq_right hk]
          exact x.2 k⟩
  else x

lemma fiberSplice_def (n : ℕ) (a : Fin (n + 1) → A) (x : OneSidedMarkovSpace T) :
    fiberSplice n a x = (by
      classical
      exact if h : IsMarkovWord T a ∧ T (a (Fin.last n)) (x.1 (n + 1)) then
        ⟨fun k ↦ if hk : k ≤ n then a ⟨k, Nat.lt_succ_of_le hk⟩ else x.1 k, fun k ↦ by
          dsimp only
          by_cases hk : k + 1 ≤ n
          · rw [dite_eq_left (by omega), dite_eq_left hk]; exact h.1 ⟨k, by omega⟩
          · by_cases hkn : k ≤ n
            · have hkeq : k = n := by omega
              subst hkeq
              rw [dite_eq_left le_rfl, dite_eq_right hk]; exact h.2
            · rw [dite_eq_right hkn, dite_eq_right hk]; exact x.2 k⟩
      else x) := rfl

lemma fiberSplice_val_le {n : ℕ} {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (ha : IsMarkovWord T a) (hax : T (a (Fin.last n)) (x.1 (n + 1))) {k : ℕ} (hk : k ≤ n) :
    (fiberSplice n a x).1 k = a ⟨k, Nat.lt_succ_of_le hk⟩ := by
  classical
  rw [fiberSplice_def, dite_eq_left ⟨ha, hax⟩]
  exact dite_eq_left hk

lemma fiberSplice_val_fin {n : ℕ} {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (ha : IsMarkovWord T a) (hax : T (a (Fin.last n)) (x.1 (n + 1))) (i : Fin (n + 1)) :
    (fiberSplice n a x).1 i.1 = a i :=
  (fiberSplice_val_le ha hax (Nat.le_of_lt_succ i.2)).trans (congrArg a (Fin.ext rfl))

lemma fiberSplice_val_gt {n : ℕ} {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (ha : IsMarkovWord T a) (hax : T (a (Fin.last n)) (x.1 (n + 1))) {k : ℕ} (hk : n < k) :
    (fiberSplice n a x).1 k = x.1 k := by
  classical
  rw [fiberSplice_def, dite_eq_left ⟨ha, hax⟩]
  exact dite_eq_right (not_le_of_gt hk)

lemma fiberSplice_of_not {n : ℕ} {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (hnot : ¬ (IsMarkovWord T a ∧ T (a (Fin.last n)) (x.1 (n + 1)))) :
    fiberSplice n a x = x := by
  classical
  rw [fiberSplice_def, dite_eq_right hnot]

lemma fiberSplice_mem_oneSidedFactorFiber {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {n : ℕ} {a : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (hx : x ∈ oneSidedFactorFiber π hπ y) (ha : IsMarkovWord T a)
    (hax : T (a (Fin.last n)) (x.1 (n + 1))) (hπa : ∀ i : Fin (n + 1), π (a i) = y.1 i.1) :
    fiberSplice n a x ∈ oneSidedFactorFiber π hπ y := by
  rw [mem_oneSidedFactorFiber_iff]
  intro k
  by_cases hk : k ≤ n
  · rw [fiberSplice_val_le ha hax hk]
    exact hπa ⟨k, Nat.lt_succ_of_le hk⟩
  · rw [fiberSplice_val_gt ha hax (lt_of_not_ge hk)]
    exact mem_oneSidedFactorFiber_iff.mp hx k

lemma continuous_fiberSplice [TopologicalSpace A] [DiscreteTopology A] (n : ℕ)
    (a : Fin (n + 1) → A) : Continuous (fiberSplice (T := T) n a) := by
  classical
  by_cases ha : IsMarkovWord T a
  · refine continuous_induced_rng.mpr (continuous_pi fun k ↦ ?_)
    let cond : OneSidedMarkovSpace T → Prop := fun x ↦ T (a (Fin.last n)) (x.1 (n + 1))
    have hcond : IsClopen {x : OneSidedMarkovSpace T | cond x} :=
      (isClopen_discrete {b : A | T (a (Fin.last n)) b}).preimage
        ((continuous_apply (n + 1)).comp continuous_subtype_val)
    have hfun : (fun x : OneSidedMarkovSpace T ↦ (fiberSplice n a x).1 k) =
        fun x ↦ if cond x then
          (if hk : k ≤ n then a ⟨k, Nat.lt_succ_of_le hk⟩ else x.1 k) else x.1 k := by
      ext x
      by_cases hcx : cond x
      · rw [ite_eq_left hcx]
        by_cases hk : k ≤ n
        · rw [dite_eq_left hk, fiberSplice_val_le ha hcx hk]
        · rw [dite_eq_right hk, fiberSplice_val_gt ha hcx (lt_of_not_ge hk)]
      · rw [ite_eq_right hcx, fiberSplice_of_not (fun h ↦ hcx h.2)]
    change Continuous fun x : OneSidedMarkovSpace T ↦ (fiberSplice n a x).1 k
    rw [hfun]
    refine Continuous.if (fun _ hx ↦ (hcond.frontier_eq ▸ hx).elim) ?_
      ((continuous_apply k).comp continuous_subtype_val)
    by_cases hk : k ≤ n
    · simp_rw [dite_eq_left hk]; exact continuous_const
    · simp_rw [dite_eq_right hk]; exact (continuous_apply k).comp continuous_subtype_val
  · rw [show (fiberSplice (T := T) n a) = id from
      funext fun x ↦ fiberSplice_of_not (fun h ↦ ha h.1)]
    exact continuous_id

private def fiberExtendRight {T : A → A → Prop} (n : ℕ) (w x : OneSidedMarkovSpace T)
    (h : T (w.1 (n + 1)) (x.1 (n + 2))) : OneSidedMarkovSpace T :=
  ⟨fun k ↦ if k ≤ n + 1 then w.1 k else x.1 k, fun k ↦ by
    dsimp only
    by_cases hk : k + 1 ≤ n + 1
    · rw [ite_eq_left (by omega), ite_eq_left hk]; exact w.2 k
    · by_cases hkn : k ≤ n + 1
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        rw [ite_eq_left le_rfl, ite_eq_right hk]; exact h
      · rw [ite_eq_right hkn, ite_eq_right hk]; exact x.2 k⟩

private lemma fiberExtendRight_val_le {T : A → A → Prop} {n : ℕ} {w x : OneSidedMarkovSpace T}
    {h : T (w.1 (n + 1)) (x.1 (n + 2))} {k : ℕ} (hk : k ≤ n + 1) :
    (fiberExtendRight n w x h).1 k = w.1 k := ite_eq_left hk

private lemma fiberExtendRight_val_gt {T : A → A → Prop} {n : ℕ} {w x : OneSidedMarkovSpace T}
    {h : T (w.1 (n + 1)) (x.1 (n + 2))} {k : ℕ} (hk : n + 1 < k) :
    (fiberExtendRight n w x h).1 k = x.1 k := ite_eq_right (not_le_of_gt hk)

private lemma fiberExtendRight_mem {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} {n : ℕ} {w x : OneSidedMarkovSpace T}
    (hw : w ∈ oneSidedFactorFiber π hπ y) (hx : x ∈ oneSidedFactorFiber π hπ y)
    (h : T (w.1 (n + 1)) (x.1 (n + 2))) :
    fiberExtendRight n w x h ∈ oneSidedFactorFiber π hπ y := by
  rw [mem_oneSidedFactorFiber_iff]; intro k
  by_cases hk : k ≤ n + 1
  · rw [fiberExtendRight_val_le hk]; exact mem_oneSidedFactorFiber_iff.mp hw k
  · rw [fiberExtendRight_val_gt (lt_of_not_ge hk)]; exact mem_oneSidedFactorFiber_iff.mp hx k

private lemma fiberSplice_fiberExtendRight {T : A → A → Prop} {n : ℕ}
    {a : Fin (n + 1) → A} {w x : OneSidedMarkovSpace T}
    (ha : IsMarkovWord T a) (hab : T (a (Fin.last n)) (w.1 (n + 1)))
    (h : T (w.1 (n + 1)) (x.1 (n + 2))) :
    fiberSplice n a (fiberExtendRight n w x h) =
      fiberSplice (n + 1) (Fin.snoc a (w.1 (n + 1))) x := by
  have ha' : IsMarkovWord T (Fin.snoc a (w.1 (n + 1))) := fun j ↦ by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.snoc_last]
      exact hab
    | cast i =>
      rw [Fin.snoc_castSucc, show (Fin.castSucc i).succ = i.succ.castSucc from Fin.ext rfl,
        Fin.snoc_castSucc]
      exact ha i
  have hax' : T ((Fin.snoc a (w.1 (n + 1)) : Fin (n + 2) → A) (Fin.last (n + 1)))
      (x.1 (n + 2)) := by
    rw [Fin.snoc_last]; exact h
  have hab' : T (a (Fin.last n)) ((fiberExtendRight n w x h).1 (n + 1)) := by
    rw [fiberExtendRight_val_le le_rfl]; exact hab
  ext k
  by_cases hk : k ≤ n
  · rw [fiberSplice_val_le ha hab' hk, fiberSplice_val_le ha' hax' (by omega),
      show (⟨k, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩ : Fin (n + 2)) =
        (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc]
  · by_cases hk1 : k = n + 1
    · subst hk1
      rw [fiberSplice_val_gt ha hab' (Nat.lt_succ_self n), fiberExtendRight_val_le le_rfl,
        fiberSplice_val_le ha' hax' le_rfl,
        show (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
        Fin.snoc_last]
    · rw [fiberSplice_val_gt ha hab' (by omega), fiberExtendRight_val_gt (by omega),
        fiberSplice_val_gt ha' hax' (by omega)]

end SplicingAndWeights

section PrefixWeightsAndPartition
variable {A B : Type*} [Fintype A] [DecidableEq A]

/-- Unnormalized backward Markov path weight
`Q(a_0, a_1) ⋯ Q(a_{n-1}, a_n) · Q(a_n, b)` ending at `b`. -/
@[expose] noncomputable def fiberPrefixWeight (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b : A) : ℝ :=
  (∏ j : Fin n, markovBackwardRatio P p (a j.castSucc) (a j.succ)) *
    markovBackwardRatio P p (a (Fin.last n)) b

lemma fiberPrefixWeight_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b : A) :
    fiberPrefixWeight P p a b =
      (∏ j : Fin n, markovBackwardRatio P p (a j.castSucc) (a j.succ)) *
        markovBackwardRatio P p (a (Fin.last n)) b := rfl

@[simp, grind =] lemma fiberPrefixWeight_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b : A) :
    fiberPrefixWeight P p a b =
      (∏ j : Fin n, markovBackwardRatio P p (a j.castSucc) (a j.succ)) *
        markovBackwardRatio P p (a (Fin.last n)) b := rfl

lemma fiberPrefixWeight_nonneg (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b : A) : 0 ≤ fiberPrefixWeight P p a b := by
  rw [fiberPrefixWeight_apply]
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) ?_ <;>
    · rw [markovBackwardRatio_apply]; positivity

lemma markovBackwardRatio_eq_zero_of_not_supportRel {P : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} {a b : A} (h : ¬ P.val.supportRel a b) :
    markovBackwardRatio P p a b = 0 := by
  rw [Matrix.supportRel_iff, not_not] at h
  simp [markovBackwardRatio_apply, h]

lemma markovBackwardRatio_pos_of_supportRel {P : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp_pos : ∀ a, 0 < p a) {a b : A} (h : P.val.supportRel a b) :
    0 < markovBackwardRatio P p a b := by
  rw [markovBackwardRatio_apply]
  exact div_pos (mul_pos (ENNReal.toReal_pos (hp_pos a).ne' (p.apply_ne_top a))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Matrix.supportRel_iff.mp h))))
    (ENNReal.toReal_pos (hp_pos b).ne' (p.apply_ne_top b))

lemma fiberPrefixWeight_eq_zero_of_not_isMarkovWord (P : Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) {n : ℕ} {a : Fin (n + 1) → A} (b : A)
    (h : ¬ IsMarkovWord P.val.supportRel a) : fiberPrefixWeight P p a b = 0 := by
  rw [isMarkovWord_iff] at h; push Not at h
  obtain ⟨j, hj⟩ := h
  rw [fiberPrefixWeight_apply,
    Finset.prod_eq_zero (f := fun j : Fin n ↦ markovBackwardRatio P p (a j.castSucc) (a j.succ))
      (Finset.mem_univ j) (markovBackwardRatio_eq_zero_of_not_supportRel hj), zero_mul]

lemma fiberPrefixWeight_eq_zero_of_not_step (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} {a : Fin (n + 1) → A} {b : A} (h : ¬ P.val.supportRel (a (Fin.last n)) b) :
    fiberPrefixWeight P p a b = 0 := by
  rw [fiberPrefixWeight_apply, markovBackwardRatio_eq_zero_of_not_supportRel h, mul_zero]

lemma fiberPrefixWeight_pos {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a, 0 < p a) {n : ℕ} {a : Fin (n + 1) → A} {b : A}
    (ha : IsMarkovWord P.val.supportRel a) (hab : P.val.supportRel (a (Fin.last n)) b) :
    0 < fiberPrefixWeight P p a b :=
  mul_pos (Finset.prod_pos fun j _ ↦ markovBackwardRatio_pos_of_supportRel hp_pos (ha j))
    (markovBackwardRatio_pos_of_supportRel hp_pos hab)

lemma fiberPrefixWeight_snoc (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b c : A) :
    fiberPrefixWeight P p (Fin.snoc a b) c =
      fiberPrefixWeight P p a b * markovBackwardRatio P p b c := by
  rw [fiberPrefixWeight_apply, fiberPrefixWeight_apply, Fin.prod_univ_castSucc, Fin.snoc_last]
  congr 1
  congr 1
  · refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Fin.snoc_castSucc, show x.castSucc.succ = x.succ.castSucc from Fin.ext rfl,
      Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, show (Fin.last n).succ = Fin.last (n + 1) from rfl, Fin.snoc_last]

lemma fiberPrefixWeight_cons (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (a₀ : A) {n : ℕ} (a : Fin (n + 1) → A) (b : A) :
    fiberPrefixWeight P p (Fin.cons a₀ a) b =
      markovBackwardRatio P p a₀ (a 0) * fiberPrefixWeight P p a b := by
  rw [fiberPrefixWeight_apply, fiberPrefixWeight_apply, Fin.prod_univ_succ]
  simp [Fin.cons_succ, mul_assoc]

section StationarySums
variable [MeasurableSpace A] [MeasurableSingletonClass A]

lemma sum_markovBackwardRatio_eq_one_right {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (b : A) : ∑ a : A, markovBackwardRatio P p a b = 1 := by
  have h0 := congrArg (fun f : A → ℝ≥0 ↦ (f b : ℝ))
    ((invariant_toKernel_toMeasure_iff_vecMul P p).mp hp_inv)
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at h0
  have hb : ∑ a : A, (p a).toReal * (P.val a b : ℝ) = (p b).toReal := by
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using h0
  simp only [markovBackwardRatio_apply]
  rw [← Finset.sum_div, hb, div_self (ENNReal.toReal_pos (hp_pos b).ne' (p.apply_ne_top b)).ne']

lemma markovBackwardRatio_le_one {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (a b : A) : markovBackwardRatio P p a b ≤ 1 := by
  rw [← sum_markovBackwardRatio_eq_one_right hp_inv hp_pos b]
  have hnn : ∀ u, 0 ≤ markovBackwardRatio P p u b := fun u ↦ by
    rw [markovBackwardRatio_apply]; positivity
  exact Finset.single_le_sum (fun u _ ↦ hnn u) (Finset.mem_univ a)

lemma sum_fiberPrefixWeight_eq_one {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (n : ℕ) (b : A) :
    ∑ a : Fin (n + 1) → A, fiberPrefixWeight P p a b = 1 := by
  induction n generalizing b with
  | zero =>
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) A).symm]
    refine (Finset.sum_congr rfl fun a₀ _ ↦ ?_).trans
      (sum_markovBackwardRatio_eq_one_right hp_inv hp_pos b)
    simp [fiberPrefixWeight_apply]
  | succ n ih =>
    let e : A × (Fin (n + 1) → A) ≃ (Fin (n + 2) → A) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun a ↦ (a 0, Fin.tail a)
        left_inv := fun ⟨a₀, v⟩ ↦ Prod.ext (by simp) (by ext i; simp)
        right_inv := fun a ↦ Fin.cons_self_tail a }
    rw [← Equiv.sum_comp e]
    simp_rw [e, Equiv.coe_fn_mk, fiberPrefixWeight_cons]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_markovBackwardRatio_eq_one_right hp_inv hp_pos, one_mul]
    exact ih b

end StationarySums

section PartitionAndPotential
variable {T' : B → B → Prop}

/-- Fibre partition function summing backward path weights over active fibre prefixes of length
`n + 1` ending at `b`. -/
@[expose] noncomputable def fiberPartitionFn (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (b : A) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
    ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1), fiberPrefixWeight P p a b

lemma fiberPartitionFn_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (b : A) :
    fiberPartitionFn P p π hπ y n b = (by
      classical
      exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1), fiberPrefixWeight P p a b) := rfl

lemma fiberPartitionFn_nonneg (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (b : A) :
    0 ≤ fiberPartitionFn P p π hπ y n b := by
  classical
  rw [fiberPartitionFn_def]
  exact Finset.sum_nonneg fun a _ ↦ fiberPrefixWeight_nonneg P p a b

lemma fiberPartitionFn_le_one [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (b : A) :
    fiberPartitionFn P p π hπ y n b ≤ 1 := by
  classical
  rw [fiberPartitionFn_def, ← sum_fiberPrefixWeight_eq_one hp_inv hp_pos n b]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
    fiberPrefixWeight_nonneg P p _ b

lemma fiberPartitionFn_pos_of_mem {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'}
    {n : ℕ} {x : OneSidedMarkovSpace P.val.supportRel}
    (hx : x ∈ oneSidedFactorFiber π hπ y) :
    0 < fiberPartitionFn P p π hπ y n (x.1 (n + 1)) := by
  classical
  rw [fiberPartitionFn_def]
  let a₀ : Fin (n + 1) → A := fun i ↦ x.1 i.1
  have ha₀_mem : a₀ ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
      ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ⟨x, hx, rfl⟩⟩
  have hpos : 0 < fiberPrefixWeight P p a₀ (x.1 (n + 1)) :=
    fiberPrefixWeight_pos hp_pos (fun j ↦ x.2 j.1) (x.2 n)
  exact hpos.trans_le (Finset.single_le_sum (fun a _ ↦ fiberPrefixWeight_nonneg P p a _) ha₀_mem)

lemma fiberPartitionFn_eq_filter_pi [DecidableEq B] (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} {n : ℕ} {x : OneSidedMarkovSpace P.val.supportRel}
    (hx : x ∈ oneSidedFactorFiber π hπ y) :
    fiberPartitionFn P p π hπ y n (x.1 (n + 1)) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
        fiberPrefixWeight P p a (x.1 (n + 1)) := by
  classical
  rw [fiberPartitionFn_def]
  refine Finset.sum_subset_zero_on_sdiff (fun a ha ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i ↦ activeFiberAlphabet_subset_naiveFiberAlphabet π hπ y i.1
      ((Finset.mem_filter.mp ha).2 i)⟩) ?_ (fun _ _ ↦ rfl)
  intro a ha
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at ha
  by_cases hm : IsMarkovWord P.val.supportRel a
  · by_cases hs : P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))
    · exfalso; apply ha.2; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      refine ⟨fiberSplice n a x, fiberSplice_mem_oneSidedFactorFiber hx hm hs ha.1.2, ?_⟩
      exact fiberSplice_val_fin hm hs i
    · exact fiberPrefixWeight_eq_zero_of_not_step P p hs
  · exact fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm

/-- The fibre potential weight `G_n^y(x)` (`main.tex` `\eqref{potGN}`, lines 689–692). -/
@[expose] noncomputable def fiberPotentialWeight (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) : ℝ :=
  fiberPrefixWeight P p (fun i : Fin (n + 1) ↦ x.1 i.1) (x.1 (n + 1)) /
    fiberPartitionFn P p π hπ y n (x.1 (n + 1))

lemma fiberPotentialWeight_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberPotentialWeight P p π hπ y n x =
      fiberPrefixWeight P p (fun i : Fin (n + 1) ↦ x.1 i.1) (x.1 (n + 1)) /
        fiberPartitionFn P p π hπ y n (x.1 (n + 1)) := rfl

@[simp, grind =] lemma fiberPotentialWeight_apply (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberPotentialWeight P p π hπ y n x =
      fiberPrefixWeight P p (fun i : Fin (n + 1) ↦ x.1 i.1) (x.1 (n + 1)) /
        fiberPartitionFn P p π hπ y n (x.1 (n + 1)) := rfl

lemma fiberPotentialWeight_nonneg (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (x : OneSidedMarkovSpace P.val.supportRel) :
    0 ≤ fiberPotentialWeight P p π hπ y n x :=
  div_nonneg (fiberPrefixWeight_nonneg P p _ _) (fiberPartitionFn_nonneg P p π hπ y n _)

lemma fiberPotentialWeight_le_one (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} {n : ℕ} {x : OneSidedMarkovSpace P.val.supportRel}
    (hx : x ∈ oneSidedFactorFiber π hπ y) :
    fiberPotentialWeight P p π hπ y n x ≤ 1 := by
  classical
  rw [fiberPotentialWeight_apply]
  by_cases hden : fiberPartitionFn P p π hπ y n (x.1 (n + 1)) = 0
  · simp [hden]
  · refine div_le_one_of_le₀ ?_ (fiberPartitionFn_nonneg P p π hπ y n _)
    rw [fiberPartitionFn_def]
    exact Finset.single_le_sum (fun a _ ↦ fiberPrefixWeight_nonneg P p a _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ⟨x, hx, rfl⟩⟩)

/-- The fibre averaging operator `P_n^y f(x)` summing `G_n^y(a x) f(a x)` over admissible
active fibre prefixes `a : Fin (n + 1) → A` (`main.tex`, lines 692–695). -/
@[expose] noncomputable def fiberAveragingOp (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
    (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
      P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))),
      fiberPotentialWeight P p π hπ y n (fiberSplice n a x) * f (fiberSplice n a x)

lemma fiberAveragingOp_def (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n f x = (by
      classical
      exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        (∀ i, a i ∈ activeFiberAlphabet π hπ y i.1) ∧ IsMarkovWord P.val.supportRel a ∧
          P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))),
          fiberPotentialWeight P p π hπ y n (fiberSplice n a x) * f (fiberSplice n a x)) := rfl

lemma fiberAveragingOp_eq_sum_div (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n f x = (by
      classical
      exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
          (fiberPrefixWeight P p a (x.1 (n + 1)) /
            fiberPartitionFn P p π hπ y n (x.1 (n + 1))) * f (fiberSplice n a x)) := by
  classical
  rw [fiberAveragingOp_def]
  refine Finset.sum_subset_zero_on_sdiff (fun a ha ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩) ?_ ?_
  · intro a ha
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at ha
    have hnot : ¬ (IsMarkovWord P.val.supportRel a ∧
        P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))) :=
      fun h ↦ ha.2 ⟨Finset.mem_univ _, ha.1.2, h.1, h.2⟩
    rcases not_and_or.mp hnot with hm | hs
    · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul]
    · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul]
  · intro a ha
    rw [Finset.mem_filter] at ha
    have hm := ha.2.2.1
    have hs := ha.2.2.2
    rw [fiberPotentialWeight_apply, fiberSplice_val_gt hm hs (Nat.lt_succ_self n),
      show (fun i : Fin (n + 1) ↦ (fiberSplice n a x).1 i.1) = a from
        funext (fiberSplice_val_fin hm hs)]

lemma fiberAveragingOp_eq_prefixSum_of_mem [DecidableEq B] (P : Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (n : ℕ) (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    fiberAveragingOp P p π hπ y n f x =
      (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
        fiberPrefixWeight P p a (x.1 (n + 1)) * f (fiberSplice n a x)) /
        (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
          fiberPrefixWeight P p a (x.1 (n + 1))) := by
  classical
  rw [fiberAveragingOp_eq_sum_div, fiberPartitionFn_eq_filter_pi P p π hπ hx, Finset.sum_div]
  refine Finset.sum_subset_zero_on_sdiff (fun a ha ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i ↦ activeFiberAlphabet_subset_naiveFiberAlphabet π hπ y i.1
      ((Finset.mem_filter.mp ha).2 i)⟩) ?_ (fun a _ ↦ ?_)
  · intro a ha
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at ha
    by_cases hm : IsMarkovWord P.val.supportRel a
    · by_cases hs : P.val.supportRel (a (Fin.last n)) (x.1 (n + 1))
      · exfalso; apply ha.2; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        exact ⟨fiberSplice n a x, fiberSplice_mem_oneSidedFactorFiber hx hm hs ha.1.2,
          fiberSplice_val_fin hm hs i⟩
      · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_mul, zero_div]
    · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_mul, zero_div]
  · ring

lemma fiberAveragingOp_one {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (n : ℕ) {x : OneSidedMarkovSpace P.val.supportRel}
    (hx : x ∈ oneSidedFactorFiber π hπ y) :
    fiberAveragingOp P p π hπ y n (fun _ ↦ 1) x = 1 := by
  classical
  rw [fiberAveragingOp_eq_sum_div]
  simp_rw [mul_one, ← Finset.sum_div, ← fiberPartitionFn_def]
  exact div_self (fiberPartitionFn_pos_of_mem hp_pos π hπ hx).ne'

lemma fiberAveragingOp_nonneg (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) {f : OneSidedMarkovSpace P.val.supportRel → ℝ}
    (hf : ∀ z, 0 ≤ f z) (x : OneSidedMarkovSpace P.val.supportRel) :
    0 ≤ fiberAveragingOp P p π hπ y n f x := by
  classical
  rw [fiberAveragingOp_def]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (fiberPotentialWeight_nonneg P p π hπ y n _) (hf _)

lemma fiberAveragingOp_add (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (f g : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n (f + g) x =
      fiberAveragingOp P p π hπ y n f x + fiberAveragingOp P p π hπ y n g x := by
  classical
  simp_rw [fiberAveragingOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma fiberAveragingOp_smul (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (c : ℝ)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n (c • f) x = c * fiberAveragingOp P p π hπ y n f x := by
  classical
  simp_rw [fiberAveragingOp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]

lemma fiberAveragingOp_sub (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) (f g : OneSidedMarkovSpace P.val.supportRel → ℝ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n (f - g) x =
      fiberAveragingOp P p π hπ y n f x - fiberAveragingOp P p π hπ y n g x := by
  classical
  simp_rw [fiberAveragingOp_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma fiberAveragingOp_mono (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) {f g : OneSidedMarkovSpace P.val.supportRel → ℝ}
    (hfg : ∀ z, f z ≤ g z) (x : OneSidedMarkovSpace P.val.supportRel) :
    fiberAveragingOp P p π hπ y n f x ≤ fiberAveragingOp P p π hπ y n g x := by
  classical
  rw [fiberAveragingOp_def, fiberAveragingOp_def]
  exact Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hfg _) (fiberPotentialWeight_nonneg P p π hπ y n _)

lemma abs_fiberAveragingOp_le (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) {f : OneSidedMarkovSpace P.val.supportRel → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, |f z| ≤ M)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    |fiberAveragingOp P p π hπ y n f x| ≤ M := by
  classical
  rw [fiberAveragingOp_eq_sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
        |(fiberPrefixWeight P p a (x.1 (n + 1)) /
          fiberPartitionFn P p π hπ y n (x.1 (n + 1))) * f (fiberSplice n a x)|
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
          ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
          (fiberPrefixWeight P p a (x.1 (n + 1)) /
            fiberPartitionFn P p π hπ y n (x.1 (n + 1))) * M := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (div_nonneg (fiberPrefixWeight_nonneg P p a _)
          (fiberPartitionFn_nonneg P p π hπ y n _))]
        exact mul_le_mul_of_nonneg_left (hf _)
          (div_nonneg (fiberPrefixWeight_nonneg P p a _) (fiberPartitionFn_nonneg P p π hπ y n _))
    _ = (fiberPartitionFn P p π hπ y n (x.1 (n + 1)) /
          fiberPartitionFn P p π hπ y n (x.1 (n + 1))) * M := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← fiberPartitionFn_def]
    _ ≤ 1 * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        by_cases h0 : fiberPartitionFn P p π hπ y n (x.1 (n + 1)) = 0
        · simp [h0]
        · rw [div_self h0]
    _ = M := one_mul M

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

lemma continuous_fiberAveragingOp [TopologicalSpace A] [DiscreteTopology A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (n : ℕ) {f : OneSidedMarkovSpace P.val.supportRel → ℝ}
    (hf : Continuous f) : Continuous (fiberAveragingOp P p π hπ y n f) := by
  classical
  rw [show fiberAveragingOp P p π hπ y n f = fun x ↦
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦
        ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
        (fiberPrefixWeight P p a (x.1 (n + 1)) /
          fiberPartitionFn P p π hπ y n (x.1 (n + 1))) * f (fiberSplice n a x) from
    funext (fiberAveragingOp_eq_sum_div P p π hπ y n f)]
  refine continuous_sum_finset _ fun a _ ↦ Continuous.mul ?_ (hf.comp (continuous_fiberSplice n a))
  exact (continuous_of_discreteTopology (f := fun b : A ↦
      fiberPrefixWeight P p a b / fiberPartitionFn P p π hπ y n b)).comp
    ((continuous_apply (n + 1)).comp continuous_subtype_val)

lemma continuous_fiberAveragingOp_factorMap [TopologicalSpace A] [DiscreteTopology A] [Finite B]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (n : ℕ)
    {f : OneSidedMarkovSpace P.val.supportRel → ℝ} (hf : Continuous f) :
    Continuous fun x : OneSidedMarkovSpace P.val.supportRel ↦
      fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x := by
  classical
  let _ := Fintype.ofFinite B
  have hfun : (fun x : OneSidedMarkovSpace P.val.supportRel ↦
        fiberAveragingOp P p π hπ (oneSidedFactorMap π hπ x) n f x) =
      fun x ↦ ∑ w : Fin (n + 1) → B,
        (if ∀ i, π (x.1 i.1) = w i then (1 : ℝ) else 0) *
          ((∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = w i),
              fiberPrefixWeight P p a (x.1 (n + 1)) * f (fiberSplice n a x)) /
            (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = w i),
              fiberPrefixWeight P p a (x.1 (n + 1)))) := by
    ext x
    have hx : x ∈ oneSidedFactorFiber π hπ (oneSidedFactorMap π hπ x) :=
      mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
    rw [fiberAveragingOp_eq_prefixSum_of_mem P p π hπ n f hx]
    let w₀ : Fin (n + 1) → B := fun i ↦ π (x.1 i.1)
    rw [Finset.sum_eq_single w₀ (fun w _ hne ↦ by
        rw [ite_eq_right (fun h ↦ hne (funext fun i ↦ (h i).symm)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ w₀) h), ite_eq_left (fun _ ↦ rfl), one_mul]
    convert rfl <;> rfl
  rw [hfun]
  refine continuous_sum_finset _ fun w _ ↦ Continuous.mul ?_ ?_
  · exact (continuous_of_discreteTopology (f := fun u : Fin (n + 1) → A ↦
        if ∀ i, π (u i) = w i then (1 : ℝ) else 0)).comp
      (continuous_pi fun i ↦ (continuous_apply i.1).comp continuous_subtype_val)
  · refine Continuous.mul ?_ ?_
    · refine continuous_sum_finset _ fun a _ ↦ Continuous.mul ?_
        (hf.comp (continuous_fiberSplice n a))
      exact (continuous_of_discreteTopology (f := fun b : A ↦ fiberPrefixWeight P p a b)).comp
        ((continuous_apply (n + 1)).comp continuous_subtype_val)
    · exact (continuous_of_discreteTopology (f := fun b : A ↦
          (∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = w i),
            fiberPrefixWeight P p a b)⁻¹)).comp
        ((continuous_apply (n + 1)).comp continuous_subtype_val)

/-- Convex-combination identity expressing `P_{n+1}^y f(x)` as a convex combination of values
`P_n^y f(z_b)` over active symbols `b ∈ activeFiberAlphabet π hπ y (n + 1)` with `T(b, x_{n+2})`. -/
lemma fiberAveragingOp_succ_eq_sum {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} (n : ℕ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    ∃ (S : Finset A) (w : A → ℝ) (z : A → OneSidedMarkovSpace P.val.supportRel),
      (∀ b ∈ S, 0 ≤ w b ∧ z b ∈ oneSidedFactorFiber π hπ y) ∧ ∑ b ∈ S, w b = 1 ∧
        ∀ f : OneSidedMarkovSpace P.val.supportRel → ℝ,
          fiberAveragingOp P p π hπ y (n + 1) f x =
            ∑ b ∈ S, w b * fiberAveragingOp P p π hπ y n f (z b) := by
  classical
  let S : Finset A := Finset.univ.filter fun b : A ↦
    b ∈ activeFiberAlphabet π hπ y (n + 1) ∧ P.val.supportRel b (x.1 (n + 2))
  let D : ℝ := fiberPartitionFn P p π hπ y (n + 1) (x.1 (n + 2))
  have hD_pos : 0 < D := fiberPartitionFn_pos_of_mem hp_pos π hπ hx
  let w : A → ℝ := fun b ↦
    fiberPartitionFn P p π hπ y n b * markovBackwardRatio P p b (x.1 (n + 2)) / D
  let z : A → OneSidedMarkovSpace P.val.supportRel := fun b ↦
    if hb : b ∈ S then
      fiberExtendRight n ((Finset.mem_filter.mp hb).2.1.choose) x
        (by rw [(Finset.mem_filter.mp hb).2.1.choose_spec.2]
            exact (Finset.mem_filter.mp hb).2.2)
    else x
  have hz_mem : ∀ b ∈ S, z b ∈ oneSidedFactorFiber π hπ y := fun b hb ↦ by
    dsimp only [z]; rw [dite_eq_left hb]
    exact fiberExtendRight_mem (Finset.mem_filter.mp hb).2.1.choose_spec.1 hx _
  have hz_coord : ∀ b ∈ S, (z b).1 (n + 1) = b := fun b hb ↦ by
    dsimp only [z]; rw [dite_eq_left hb, fiberExtendRight_val_le le_rfl]
    exact (Finset.mem_filter.mp hb).2.1.choose_spec.2
  have hw_nn : ∀ b ∈ S, 0 ≤ w b := fun b _ ↦ div_nonneg (mul_nonneg
    (fiberPartitionFn_nonneg P p π hπ y n b) (by rw [markovBackwardRatio_apply]; positivity))
    hD_pos.le
  let e : A × (Fin (n + 1) → A) ≃ (Fin (n + 2) → A) :=
    { toFun := fun q ↦ Fin.snoc q.2 q.1
      invFun := fun a ↦ (a (Fin.last (n + 1)), Fin.init a)
      left_inv := fun ⟨b, a⟩ ↦ Prod.ext (by simp) (by ext i; simp)
      right_inv := fun a ↦ Fin.snoc_init_self a }
  let P_n : Finset (Fin (n + 1) → A) := Finset.univ.filter fun a : Fin (n + 1) → A ↦
    ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1
  let P_n1 : Finset (Fin (n + 2) → A) := Finset.univ.filter fun a : Fin (n + 2) → A ↦
    ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1
  let S₀ : Finset A := Finset.univ.filter fun b : A ↦ b ∈ activeFiberAlphabet π hπ y (n + 1)
  have he_bij : ∀ q ∈ S₀ ×ˢ P_n, e q ∈ P_n1 := fun ⟨b, a⟩ hq ↦ by
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [e] using hq.1.2
    | cast j => simpa [e] using hq.2.2 j
  have he_surj : ∀ a ∈ P_n1, ∃ q, ∃ (_ : q ∈ S₀ ×ˢ P_n), e q = a := fun a ha ↦ by
    rw [Finset.mem_filter] at ha
    refine ⟨(a (Fin.last (n + 1)), Fin.init a), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha.2 (Fin.last (n + 1))⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun j ↦ by simpa [Fin.init_def] using ha.2 j.castSucc⟩⟩,
      Fin.snoc_init_self a⟩
  have hsum_split : ∀ g : (Fin (n + 2) → A) → ℝ,
      ∑ a ∈ P_n1, g a = ∑ b ∈ S₀, ∑ a ∈ P_n, g (Fin.snoc a b) := fun g ↦ by
    rw [← Finset.sum_product']
    exact (Finset.sum_bij (fun q _ ↦ e q) he_bij (fun q₁ _ q₂ _ h ↦ e.injective h)
      he_surj (fun _ _ ↦ rfl)).symm
  have hD_eq : D = ∑ b ∈ S, fiberPartitionFn P p π hπ y n b *
      markovBackwardRatio P p b (x.1 (n + 2)) := by
    dsimp only [D]; rw [fiberPartitionFn_def]
    change ∑ a ∈ P_n1, fiberPrefixWeight P p a (x.1 (n + 2)) = _
    rw [hsum_split]
    simp_rw [fiberPrefixWeight_snoc, ← Finset.sum_mul]
    simp only [P_n, ← fiberPartitionFn_def]
    rw [← Finset.sum_filter_add_sum_filter_not S₀ (fun b ↦ P.val.supportRel b (x.1 (n + 2)))]
    have hS_eq : S₀.filter (fun b ↦ P.val.supportRel b (x.1 (n + 2))) = S := by
      ext b; simp [S₀, S]
    have hzero : ∑ b ∈ S₀.filter (fun b ↦ ¬ P.val.supportRel b (x.1 (n + 2))),
        fiberPartitionFn P p π hπ y n b * markovBackwardRatio P p b (x.1 (n + 2)) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        rw [markovBackwardRatio_eq_zero_of_not_supportRel (Finset.mem_filter.mp hb).2, mul_zero]
    rw [hS_eq, hzero, add_zero]
  have hw_sum : ∑ b ∈ S, w b = 1 := by
    simp_rw [w, ← Finset.sum_div, ← hD_eq]; exact div_self hD_pos.ne'
  refine ⟨S, w, z, fun b hb ↦ ⟨hw_nn b hb, hz_mem b hb⟩, hw_sum, fun f ↦ ?_⟩
  rw [fiberAveragingOp_eq_sum_div]
  change ∑ a ∈ P_n1, (fiberPrefixWeight P p a (x.1 (n + 2)) / D) *
      f (fiberSplice (n + 1) a x) = _
  rw [hsum_split]
  rw [← Finset.sum_filter_add_sum_filter_not S₀ (fun b ↦ P.val.supportRel b (x.1 (n + 2)))]
  have hS_eq : S₀.filter (fun b ↦ P.val.supportRel b (x.1 (n + 2))) = S := by
    ext b; simp [S₀, S]
  have hzero_out : ∑ b ∈ S₀.filter (fun b ↦ ¬ P.val.supportRel b (x.1 (n + 2))),
      ∑ a ∈ P_n, (fiberPrefixWeight P p (Fin.snoc a b) (x.1 (n + 2)) / D) *
        f (fiberSplice (n + 1) (Fin.snoc a b) x) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [fiberPrefixWeight_snoc,
        markovBackwardRatio_eq_zero_of_not_supportRel (Finset.mem_filter.mp hb).2,
        mul_zero, zero_div, zero_mul]
  rw [hS_eq, hzero_out, add_zero]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hzb := hz_mem b hb
  have hzb_c := hz_coord b hb
  have hden_b : 0 < fiberPartitionFn P p π hπ y n ((z b).1 (n + 1)) :=
    fiberPartitionFn_pos_of_mem hp_pos π hπ hzb
  rw [hzb_c] at hden_b
  rw [fiberAveragingOp_eq_sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : IsMarkovWord P.val.supportRel a ∧ P.val.supportRel (a (Fin.last n)) b
  · have h_splice : fiberSplice (n + 1) (Fin.snoc a b) x = fiberSplice n a (z b) := by
      dsimp only [z]; rw [dite_eq_left hb]
      set w₀ := (Finset.mem_filter.mp hb).2.1.choose
      have hw₀ : w₀.1 (n + 1) = b := (Finset.mem_filter.mp hb).2.1.choose_spec.2
      have hsub := fiberSplice_fiberExtendRight (n := n) (a := a) (w := w₀) (x := x) ha.1
        (hw₀.symm ▸ ha.2) (hw₀.symm ▸ (Finset.mem_filter.mp hb).2.2)
      exact (congrArg (fun u ↦ fiberSplice (n + 1) (Fin.snoc a u) x) hw₀).symm.trans hsub.symm
    rw [h_splice, fiberPrefixWeight_snoc, hzb_c]
    dsimp only [w]
    field_simp [hD_pos.ne', hden_b.ne']
  · rcases not_and_or.mp ha with hm | hs
    · rw [fiberPrefixWeight_snoc, hzb_c,
        fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm]
      simp only [zero_mul, zero_div, mul_zero]
    · rw [fiberPrefixWeight_snoc, hzb_c, fiberPrefixWeight_eq_zero_of_not_step P p hs]
      simp only [zero_mul, zero_div, mul_zero]

/-- Tower / semigroup idempotence `P_n^y (P_k^y f) x = P_n^y f x` for `k ≤ n` and `x ∈ Ω_y`. -/
lemma fiberAveragingOp_comp_of_le {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : OneSidedMarkovSpace T'} {k n : ℕ} (hkn : k ≤ n)
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ)
    {x : OneSidedMarkovSpace P.val.supportRel} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    fiberAveragingOp P p π hπ y n (fiberAveragingOp P p π hπ y k f) x =
      fiberAveragingOp P p π hπ y n f x := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction m generalizing x with
  | zero =>
    rw [Nat.add_zero, fiberAveragingOp_eq_sum_div]
    have htail : ∀ a : Fin (k + 1) → A,
        IsMarkovWord P.val.supportRel a → P.val.supportRel (a (Fin.last k)) (x.1 (k + 1)) →
          fiberAveragingOp P p π hπ y k f (fiberSplice k a x) =
            fiberAveragingOp P p π hπ y k f x := fun a hm hs ↦ by
      rw [fiberAveragingOp_eq_sum_div, fiberAveragingOp_eq_sum_div]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [fiberSplice_val_gt hm hs (Nat.lt_succ_self k)]
      by_cases ha' : IsMarkovWord P.val.supportRel a' ∧
          P.val.supportRel (a' (Fin.last k)) (x.1 (k + 1))
      · have h_eq : fiberSplice k a' (fiberSplice k a x) = fiberSplice k a' x := by
          ext r; by_cases hr : r ≤ k
          · rw [fiberSplice_val_le ha'.1 (by
              rw [fiberSplice_val_gt hm hs (Nat.lt_succ_self k)]; exact ha'.2) hr,
              fiberSplice_val_le ha'.1 ha'.2 hr]
          · rw [fiberSplice_val_gt ha'.1 (by
              rw [fiberSplice_val_gt hm hs (Nat.lt_succ_self k)]; exact ha'.2) (lt_of_not_ge hr),
              fiberSplice_val_gt hm hs (lt_of_not_ge hr),
              fiberSplice_val_gt ha'.1 ha'.2 (lt_of_not_ge hr)]
        rw [h_eq]
      · rcases not_and_or.mp ha' with hm' | hs'
        · simp only [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm', zero_div, zero_mul]
        · simp only [fiberPrefixWeight_eq_zero_of_not_step P p hs', zero_div, zero_mul]
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → A ↦
            ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
            (fiberPrefixWeight P p a (x.1 (k + 1)) /
              fiberPartitionFn P p π hπ y k (x.1 (k + 1))) *
              fiberAveragingOp P p π hπ y k f (fiberSplice k a x)
        = ∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → A ↦
            ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
            (fiberPrefixWeight P p a (x.1 (k + 1)) /
              fiberPartitionFn P p π hπ y k (x.1 (k + 1))) *
              fiberAveragingOp P p π hπ y k f x := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : IsMarkovWord P.val.supportRel a ∧
              P.val.supportRel (a (Fin.last k)) (x.1 (k + 1))
          · rw [htail a ha.1 ha.2]
          · rcases not_and_or.mp ha with hm | hs
            · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul,
                zero_mul]
            · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul, zero_mul]
      _ = (∑ a ∈ Finset.univ.filter (fun a : Fin (k + 1) → A ↦
              ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1),
              fiberPrefixWeight P p a (x.1 (k + 1)) /
                fiberPartitionFn P p π hπ y k (x.1 (k + 1))) *
            fiberAveragingOp P p π hπ y k f x := (Finset.sum_mul _ _ _).symm
      _ = 1 * fiberAveragingOp P p π hπ y k f x := by
          rw [← Finset.sum_div, ← fiberPartitionFn_def,
            div_self (fiberPartitionFn_pos_of_mem hp_pos π hπ hx).ne']
      _ = fiberAveragingOp P p π hπ y k f x := one_mul _
  | succ m ih =>
    rw [← add_assoc]
    obtain ⟨S, w, z, hS, _, hstep⟩ := fiberAveragingOp_succ_eq_sum hp_pos π hπ (k + m) hx
    rw [hstep (fiberAveragingOp P p π hπ y k f), hstep f]
    exact Finset.sum_congr rfl fun b hb ↦ by rw [ih (hS b hb).2]

/-- A Borel probability measure `μy` supported on the fibre `Ω_y` is a **non-homogeneous
equilibrium state** associated with `G^y` (`main.tex`, lines 693–697) if
`∫ P_n^y f dμy = ∫ f dμy` for all `n : ℕ` and all continuous functions `f : C(Ω, ℝ)`. -/
@[expose] def IsFibreEquilibriumState [TopologicalSpace A] [MeasurableSpace A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (μy : Measure (OneSidedMarkovSpace P.val.supportRel)) : Prop :=
  IsProbabilityMeasure μy ∧ μy (oneSidedFactorFiber π hπ y)ᶜ = 0 ∧
    ∀ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
      ∫ x, fiberAveragingOp P p π hπ y n f x ∂μy = ∫ x, f x ∂μy

lemma isFibreEquilibriumState_def [TopologicalSpace A] [MeasurableSpace A]
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') (μy : Measure (OneSidedMarkovSpace P.val.supportRel)) :
    IsFibreEquilibriumState P p π hπ y μy =
      (IsProbabilityMeasure μy ∧ μy (oneSidedFactorFiber π hπ y)ᶜ = 0 ∧
        ∀ (n : ℕ) (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)),
          ∫ x, fiberAveragingOp P p π hπ y n f x ∂μy = ∫ x, f x ∂μy) := rfl

lemma IsFibreEquilibriumState.isProbabilityMeasure [TopologicalSpace A] [MeasurableSpace A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} {μy : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsFibreEquilibriumState P p π hπ y μy) : IsProbabilityMeasure μy := h.1

lemma IsFibreEquilibriumState.fiber_compl_eq_zero [TopologicalSpace A] [MeasurableSpace A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} {μy : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsFibreEquilibriumState P p π hπ y μy) :
    μy (oneSidedFactorFiber π hπ y)ᶜ = 0 := h.2.1

lemma IsFibreEquilibriumState.integral_fiberAveragingOp [TopologicalSpace A] [MeasurableSpace A]
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {y : OneSidedMarkovSpace T'} {μy : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (h : IsFibreEquilibriumState P p π hπ y μy) (n : ℕ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∫ x, fiberAveragingOp P p π hπ y n f x ∂μy = ∫ x, f x ∂μy := h.2.2 n f

end PartitionAndPotential

end PrefixWeightsAndPartition

end FibreAveraging

end Dynamics

end Papers.arxiv_2101_00608
