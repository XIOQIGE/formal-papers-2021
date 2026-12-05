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

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Papers.arxiv_2101_00608.BadConfigurations
public import Papers.arxiv_2101_00608.FibreEquilibrium

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Uniform Doeblin Contraction and Fan–Pollicott Fibre Equilibrium States

This module formalizes the uniform Doeblin minorization / contraction estimate and Fan–Pollicott
Corollary 4.5 (`§4.2`, `main.tex`, lines 700–710) of S. Berghout and E. Verbitskiy, *On regularity
of functions of Markov chains* (`main.tex`). Proposition 4.6,
Yoo's Theorem 2.3, and Harris's Theorem 2.2 follow in `Papers.«arxiv-2101.00608».YooHarris`.

## Main declarations

1. **Minimum backward transition ratio & uniform Doeblin contraction**:
   `Dynamics.minBackwardRatio`, `Dynamics.le_minBackwardRatio_iff`,
   `Dynamics.minBackwardRatio_pos`, `Dynamics.minBackwardRatio_le_of_supportRel`,
   `Dynamics.prod_ge_pow_of_isMarkovWord`, `Dynamics.exists_contraction_fiberAveragingOp`.
2. **Fan–Pollicott Corollary 4.5 (`§4.2`, `\eqref{convergencefibre}`)**:
   `Dynamics.fiberEquilibriumFunctional`, `Dynamics.fiberEquilibriumFunctional_def`,
   `Dynamics.fiberEquilibriumMeasure`, `Dynamics.integral_fiberEquilibriumMeasure`,
   `Dynamics.tendsto_fiberAveragingOp_uniform`,
   `Dynamics.isProbabilityMeasure_fiberEquilibriumMeasure`,
   `Dynamics.fiberEquilibriumMeasure_compl_eq_zero`,
   `Dynamics.isFibreEquilibriumState_fiberEquilibriumMeasure`,
   `Dynamics.IsFibreEquilibriumState.eq_fiberEquilibriumMeasure`,
   `Dynamics.existsUnique_isFibreEquilibriumState_of_isTransitiveNonhomogSFT`.

## Source correspondence

- `§4.2` (`main.tex`, lines 700–710): Fan–Pollicott Corollary 4.5 (`\eqref{convergencefibre}`)
  establishing uniform convergence of `P_n^y f` and existence/uniqueness of non-homogeneous
  equilibrium states `μ^y`.

## Formalization notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Uniform Doeblin Minorization and Oscillation Contraction for `fiberAveragingOp` -/

section UniformDoeblinContraction

private lemma exists_supportRel_of_rowStochastic {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) :
    ∃ e : A × A, P.val.supportRel e.1 e.2 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hsum : ∑ b : A, P.val a b = 1 := _root_.Matrix.sum_row_of_mem_rowStochastic P.property a
  have hne0 : ∑ b : A, P.val a b ≠ 0 := by rw [hsum]; exact one_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  exact ⟨(a, b), _root_.Matrix.supportRel_iff.mpr hb⟩

/-- Minimum backward Markov transition ratio `markovBackwardRatio P p a b` over all
`P`-admissible edges `(a, b)`. -/
noncomputable def minBackwardRatio {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) : ℝ := by
  classical
  let edges : Finset (A × A) := Finset.univ.filter fun e : A × A ↦ P.val.supportRel e.1 e.2
  have hne : edges.Nonempty := by
    obtain ⟨e, he⟩ := exists_supportRel_of_rowStochastic P
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  exact edges.inf' hne fun e ↦ markovBackwardRatio P p e.1 e.2

/-- Lower bound characterization of `minBackwardRatio`. -/
lemma le_minBackwardRatio_iff {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {c : ℝ} :
    c ≤ minBackwardRatio P p ↔
      ∀ a b : A, P.val.supportRel a b → c ≤ markovBackwardRatio P p a b := by
  classical
  rw [minBackwardRatio, Finset.le_inf'_iff]
  exact ⟨fun h a b hab ↦ h (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩),
    fun h e he ↦ h e.1 e.2 (Finset.mem_filter.mp he).2⟩

/-- When `p` is strictly positive everywhere, `minBackwardRatio P p > 0`. -/
lemma minBackwardRatio_pos {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a) :
    0 < minBackwardRatio P p := by
  classical
  rw [minBackwardRatio, Finset.lt_inf'_iff]
  intro e he
  exact markovBackwardRatio_pos_of_supportRel hp_pos (Finset.mem_filter.mp he).2

/-- `minBackwardRatio P p` bounds `markovBackwardRatio P p a b` below on every admissible edge. -/
lemma minBackwardRatio_le_of_supportRel {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) {a b : A}
    (h : P.val.supportRel a b) :
    minBackwardRatio P p ≤ markovBackwardRatio P p a b := by
  classical
  exact Finset.inf'_le (fun e : A × A ↦ markovBackwardRatio P p e.1 e.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), h⟩)

/-- For a stationary positive PMF `p`, `minBackwardRatio P p ≤ 1`. -/
lemma minBackwardRatio_le_one {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) :
    minBackwardRatio P p ≤ 1 := by
  obtain ⟨e, he⟩ := exists_supportRel_of_rowStochastic P
  exact (minBackwardRatio_le_of_supportRel P p he).trans
    (markovBackwardRatio_le_one hp_inv hp_pos e.1 e.2)

private def concatWord {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A) (v : Fin (s + 1) → A) :
    Fin (L + s + 2) → A :=
  fun i ↦ if h : i.1 < L + 1 then a ⟨i.1, h⟩ else v ⟨i.1 - (L + 1), by omega⟩

private lemma concatWord_left {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A) (v : Fin (s + 1) → A)
    (i : Fin (L + 1)) : concatWord a v ⟨i.1, by omega⟩ = a i := by
  dsimp only [concatWord]; exact dite_eq_left i.2

private lemma concatWord_right {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A) (v : Fin (s + 1) → A)
    (j : Fin (s + 1)) : concatWord a v ⟨L + 1 + j.1, by omega⟩ = v j := by
  dsimp only [concatWord]
  rw [dite_eq_right (by omega)]
  exact congrArg v (Fin.ext (by dsimp; omega))

private def concatWordEquiv (A : Type*) (L s : ℕ) :
    (Fin (L + 1) → A) × (Fin (s + 1) → A) ≃ (Fin (L + s + 2) → A) where
  toFun q := concatWord q.1 q.2
  invFun u := (fun i ↦ u ⟨i.1, by omega⟩, fun j ↦ u ⟨L + 1 + j.1, by omega⟩)
  left_inv q := Prod.ext (funext fun i ↦ concatWord_left q.1 q.2 i)
    (funext fun j ↦ concatWord_right q.1 q.2 j)
  right_inv u := funext fun k ↦ by
    dsimp only [concatWord]
    by_cases hk : k.1 < L + 1
    · rw [dite_eq_left hk]
    · rw [dite_eq_right hk]; exact congrArg u (Fin.ext (by dsimp; omega))

private lemma concatWord_snoc {A : Type*} {L s : ℕ} (a : Fin (L + 1) → A) (v : Fin (s + 2) → A) :
    concatWord a v = Fin.snoc (concatWord a (Fin.init v)) (v (Fin.last (s + 1))) := by
  ext k
  by_cases hk : k.1 < L + s + 2
  · let k₀ : Fin (L + s + 2) := ⟨k.1, hk⟩
    have hcast : k = k₀.castSucc := Fin.ext rfl
    conv_rhs => rw [hcast, Fin.snoc_castSucc]
    dsimp only [concatWord, k₀]
    by_cases h1 : k.1 < L + 1
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right h1]; rfl
  · conv_rhs =>
      dsimp only [Fin.snoc]; rw [dite_eq_right (by omega : ¬ k.1 < L + (s + 1) + 1), cast_eq]
    dsimp only [concatWord]
    rw [dite_eq_right (by omega)]
    exact congrArg v (Fin.ext (by simp [Fin.last]; omega))

private lemma fiberPrefixWeight_concatWord {A : Type*} [Fintype A] [DecidableEq A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) {L s : ℕ}
    (a : Fin (L + 1) → A) (v : Fin (s + 1) → A) (d : A) :
    fiberPrefixWeight P p (concatWord a v) d =
      fiberPrefixWeight P p a (v 0) * fiberPrefixWeight P p v d := by
  induction s generalizing d with
  | zero =>
    have hconcat : concatWord a v = Fin.snoc a (v 0) := by
      ext k
      by_cases hk : k.1 < L + 1
      · let k₀ : Fin (L + 1) := ⟨k.1, hk⟩
        have hcast : k = k₀.castSucc := Fin.ext rfl
        conv_rhs => rw [hcast, Fin.snoc_castSucc]
        dsimp only [concatWord, k₀]
        exact dite_eq_left hk
      · have hkeq : k = Fin.last (L + 1) := Fin.ext (by simp [Fin.last]; omega)
        conv_rhs => rw [hkeq, Fin.snoc_last]
        dsimp only [concatWord]
        rw [dite_eq_right (by omega)]
        exact congrArg v (Fin.ext (by omega))
    rw [hconcat, fiberPrefixWeight_snoc, fiberPrefixWeight_apply P p v d]
    simp [Fin.last]
  | succ s ih =>
    rw [concatWord_snoc, fiberPrefixWeight_snoc, ih (Fin.init v) (v (Fin.last (s + 1))),
      mul_assoc, ← fiberPrefixWeight_snoc, Fin.snoc_init_self]
    rfl

/-- Lower bound for `fiberPrefixWeight P p v d` on an admissible `(s + 1)`-word connecting to
`d`: `minBackwardRatio P p ^ (s + 1) ≤ fiberPrefixWeight P p v d`. -/
lemma prod_ge_pow_of_isMarkovWord {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {s : ℕ} {v : Fin (s + 1) → A} {d : A}
    (hv : IsMarkovWord P.val.supportRel v) (hvd : P.val.supportRel (v (Fin.last s)) d) :
    minBackwardRatio P p ^ (s + 1) ≤ fiberPrefixWeight P p v d := by
  have hnn : 0 ≤ minBackwardRatio P p := by
    classical
    rw [minBackwardRatio]
    exact (Finset.le_inf'_iff _ _).mpr fun e _ ↦ by rw [markovBackwardRatio_apply]; positivity
  rw [fiberPrefixWeight_apply, pow_succ]
  have hprod : minBackwardRatio P p ^ s ≤
      ∏ j : Fin s, markovBackwardRatio P p (v j.castSucc) (v j.succ) := by
    calc minBackwardRatio P p ^ s
        = ∏ _j : Fin s, minBackwardRatio P p := by simp
      _ ≤ ∏ j : Fin s, markovBackwardRatio P p (v j.castSucc) (v j.succ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hnn) fun j _ ↦
            minBackwardRatio_le_of_supportRel P p (hv j)
  exact mul_le_mul hprod (minBackwardRatio_le_of_supportRel P p hvd) hnn
    (Finset.prod_nonneg fun j _ ↦ by rw [markovBackwardRatio_apply]; positivity)

private noncomputable def fiberRefVal {A : Type*} {T : A → A → Prop}
    (f : OneSidedMarkovSpace T → ℝ) (r : ℕ) (a : Fin (r + 1) → A) : ℝ := by
  classical exact if h : (oneSidedCylinder T a).Nonempty then f h.choose else 0

private lemma abs_fiberRefVal_le {A : Type*} {T : A → A → Prop} {f : OneSidedMarkovSpace T → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (r : ℕ) (a : Fin (r + 1) → A) :
    |fiberRefVal f r a| ≤ M := by
  classical
  dsimp only [fiberRefVal]
  split_ifs
  · exact hf _
  · simpa using hM

private lemma abs_sub_fiberRefVal_le {A : Type*} {T : A → A → Prop}
    {f : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) {r n : ℕ} (hrn : r ≤ n)
    {u : Fin (n + 1) → A} {x : OneSidedMarkovSpace T}
    (hu : IsMarkovWord T u) (hux : T (u (Fin.last n)) (x.1 (n + 1))) :
    |f (fiberSplice n u x) - fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩)| ≤
      oneSidedVar (r + 1) f := by
  classical
  let a : Fin (r + 1) → A := fun i ↦ u ⟨i.1, by omega⟩
  have hne : (oneSidedCylinder T a).Nonempty := ⟨fiberSplice n u x,
    mem_oneSidedCylinder_iff.mpr fun i ↦
      fiberSplice_val_le hu hux (Nat.le_trans (Nat.le_of_lt_succ i.2) hrn)⟩
  dsimp only [fiberRefVal]
  rw [dite_eq_left hne]
  have hbdd : BddAbove {t : ℝ | ∃ z₁ z₂ : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo (r + 1) z₁ z₂ ∧ t = |f z₁ - f z₂|} := ⟨2 * M, by
    rintro _ ⟨z₁, z₂, _, rfl⟩
    linarith [abs_sub (f z₁) (f z₂), hf z₁, hf z₂]⟩
  rw [oneSidedVar_def]
  refine le_csSup hbdd ⟨fiberSplice n u x, hne.choose, fun k hk ↦ ?_, rfl⟩
  have h1 : (fiberSplice n u x).1 k = a ⟨k, hk⟩ :=
    fiberSplice_val_le hu hux (Nat.le_trans (Nat.le_of_lt_succ hk) hrn)
  have h2 : hne.choose.1 k = a ⟨k, hk⟩ := hne.choose_spec ⟨k, hk⟩
  exact h1.trans h2.symm

private noncomputable def fiberSummary {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (r k : ℕ) (b : A) : ℝ := by
  classical
  exact ∑ u ∈ Finset.univ.filter (fun u : Fin (r + k + 1) → A ↦
      ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1),
    (fiberPrefixWeight P p u b / fiberPartitionFn P p π hπ y (r + k) b) *
      fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩)

private lemma abs_fiberAveragingOp_sub_fiberSummary_le {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'}
    {f : OneSidedMarkovSpace P.val.supportRel → ℝ} {M : ℝ} (hf : ∀ z, |f z| ≤ M)
    (r k : ℕ) {x : OneSidedMarkovSpace P.val.supportRel}
    (hx : x ∈ oneSidedFactorFiber π hπ y) :
    |fiberAveragingOp P p π hπ y (r + k) f x - fiberSummary P p π hπ y f r k (x.1 (r + k + 1))| ≤
      oneSidedVar (r + 1) f := by
  classical
  let act := Finset.univ.filter (fun u : Fin (r + k + 1) → A ↦
    ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1)
  let Z : ℝ := fiberPartitionFn P p π hπ y (r + k) (x.1 (r + k + 1))
  have hZ_pos : 0 < Z := fiberPartitionFn_pos_of_mem hp_pos π hπ hx
  rw [fiberAveragingOp_eq_sum_div, fiberSummary, ← Finset.sum_sub_distrib]
  have hsub_eq : ∀ u ∈ act,
      (fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) * f (fiberSplice (r + k) u x) -
        (fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) *
          fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩) =
      (fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) *
        (f (fiberSplice (r + k) u x) -
          fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩)) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hsub_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u ∈ act, |(fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) *
          (f (fiberSplice (r + k) u x) -
            fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩))|
      ≤ ∑ u ∈ act, (fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) * oneSidedVar (r + 1) f := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hw_nn : 0 ≤ fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z :=
          div_nonneg (fiberPrefixWeight_nonneg P p u _) hZ_pos.le
        rw [abs_mul, abs_of_nonneg hw_nn]
        by_cases hu : IsMarkovWord P.val.supportRel u ∧
            P.val.supportRel (u (Fin.last (r + k))) (x.1 (r + k + 1))
        · exact mul_le_mul_of_nonneg_left
            (abs_sub_fiberRefVal_le hf (Nat.le_add_right r k) hu.1 hu.2) hw_nn
        · rcases not_and_or.mp hu with hm | hs
          · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_div, zero_mul,
              zero_mul]
          · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_div, zero_mul, zero_mul]
    _ = (∑ u ∈ act, fiberPrefixWeight P p u (x.1 (r + k + 1)) / Z) * oneSidedVar (r + 1) f :=
        (Finset.sum_mul _ _ _).symm
    _ = (Z / Z) * oneSidedVar (r + 1) f := by rw [← Finset.sum_div, ← fiberPartitionFn_def]
    _ = oneSidedVar (r + 1) f := by rw [div_self hZ_pos.ne', one_mul]

private lemma abs_fiberSummary_le {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : OneSidedMarkovSpace T'}
    {f : OneSidedMarkovSpace P.val.supportRel → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, |f z| ≤ M)
    (r k : ℕ) {b : A} (hb : b ∈ activeFiberAlphabet π hπ y (r + k + 1)) :
    |fiberSummary P p π hπ y f r k b| ≤ M := by
  classical
  obtain ⟨x, hx, hxb⟩ := hb
  have hZ_pos : 0 < fiberPartitionFn P p π hπ y (r + k) b :=
    hxb ▸ fiberPartitionFn_pos_of_mem hp_pos π hπ hx
  rw [fiberSummary]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ u ∈ Finset.univ.filter (fun u : Fin (r + k + 1) → A ↦
          ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1),
          |(fiberPrefixWeight P p u b / fiberPartitionFn P p π hπ y (r + k) b) *
            fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩)|
      ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (r + k + 1) → A ↦
            ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1),
          (fiberPrefixWeight P p u b / fiberPartitionFn P p π hπ y (r + k) b) * M := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hw_nn : 0 ≤ fiberPrefixWeight P p u b / fiberPartitionFn P p π hπ y (r + k) b :=
          div_nonneg (fiberPrefixWeight_nonneg P p u b) hZ_pos.le
        rw [abs_mul, abs_of_nonneg hw_nn]
        exact mul_le_mul_of_nonneg_left (abs_fiberRefVal_le hM hf r _) hw_nn
    _ = (fiberPartitionFn P p π hπ y (r + k) b / fiberPartitionFn P p π hπ y (r + k) b) * M := by
        rw [← Finset.sum_mul, ← Finset.sum_div, ← fiberPartitionFn_def]
    _ = M := by rw [div_self hZ_pos.ne', one_mul]

private noncomputable def fiberBlockWeight {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : ℝ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v : Fin (s + 1) → A ↦
      v 0 = b ∧ ∀ j : Fin (s + 1), v j ∈ activeFiberAlphabet π hπ y (t + j.1)),
    fiberPrefixWeight P p v d

private lemma fiberBlockWeight_nonneg {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : 0 ≤ fiberBlockWeight P p π hπ y t s b d := by
  classical
  rw [fiberBlockWeight]
  exact Finset.sum_nonneg fun v _ ↦ fiberPrefixWeight_nonneg P p v d

private lemma fiberBlockWeight_le_one {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (t s : ℕ) (b d : A) : fiberBlockWeight P p π hπ y t s b d ≤ 1 := by
  classical
  rw [fiberBlockWeight, ← sum_fiberPrefixWeight_eq_one hp_inv hp_pos s d]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
    fiberPrefixWeight_nonneg P p _ d

private lemma fiberBlockWeight_expansion {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T')
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (r k s : ℕ) {d : A}
    (hd : d ∈ activeFiberAlphabet π hπ y (r + k + s + 2)) :
    let act := @Finset.filter A (fun b ↦ b ∈ activeFiberAlphabet π hπ y (r + k + 1))
      (Classical.decPred _) Finset.univ
    let W := fun b : A ↦
      fiberPartitionFn P p π hπ y (r + k) b *
        fiberBlockWeight P p π hπ y (r + k + 1) s b d /
        fiberPartitionFn P p π hπ y (r + k + s + 1) d
    (∀ b ∈ act, 0 ≤ W b) ∧ (∑ b ∈ act, W b = 1) ∧
      fiberSummary P p π hπ y f r (k + s + 1) d =
        ∑ b ∈ act, W b * fiberSummary P p π hπ y f r k b := by
  classical
  intro act W
  obtain ⟨xd, hxd, hxd_val⟩ := hd
  have hD_pos : 0 < fiberPartitionFn P p π hπ y (r + k + s + 1) d :=
    hxd_val ▸ fiberPartitionFn_pos_of_mem hp_pos π hπ hxd
  have hW_nn : ∀ b ∈ act, 0 ≤ W b := fun b _ ↦ div_nonneg (mul_nonneg
    (fiberPartitionFn_nonneg P p π hπ y (r + k) b)
    (fiberBlockWeight_nonneg P p π hπ y (r + k + 1) s b d)) hD_pos.le
  let L := r + k
  let e := concatWordEquiv A L s
  let P₁ := Finset.univ.filter (fun a : Fin (L + 1) → A ↦
    ∀ i, a i ∈ activeFiberAlphabet π hπ y i.1)
  let P₂ := Finset.univ.filter (fun v : Fin (s + 1) → A ↦
    ∀ j, v j ∈ activeFiberAlphabet π hπ y (L + 1 + j.1))
  let P₁₂ := Finset.univ.filter (fun u : Fin (L + s + 2) → A ↦
    ∀ i, u i ∈ activeFiberAlphabet π hπ y i.1)
  have hsum_split : ∀ g : (Fin (L + s + 2) → A) → ℝ,
      ∑ u ∈ P₁₂, g u = ∑ a ∈ P₁, ∑ v ∈ P₂, g (concatWord a v) := fun g ↦ by
    rw [← Finset.sum_product' (s := P₁) (t := P₂)]
    refine (Finset.sum_bij (fun q _ ↦ e q) ?_ (fun q₁ _ q₂ _ h ↦ e.injective h) ?_
      fun _ _ ↦ rfl).symm
    · rintro ⟨a, v⟩ hq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hq
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      change concatWord a v i ∈ activeFiberAlphabet π hπ y i.1
      dsimp only [concatWord]
      split_ifs with hi
      · exact hq.1.2 ⟨i.1, hi⟩
      · have hj := hq.2.2 ⟨i.1 - (L + 1), by omega⟩
        simpa only [show L + 1 + (i.1 - (L + 1)) = i.1 by omega] using hj
    · intro u hu
      rw [Finset.mem_filter] at hu
      refine ⟨e.symm u, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ hu.2 ⟨i.1, by omega⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j ↦ hu.2 ⟨L + 1 + j.1, by omega⟩⟩⟩, e.apply_symm_apply u⟩
  have hsum_P2 : ∀ F : (Fin (L + 1) → A) → A → ℝ,
      ∑ u ∈ P₁₂, fiberPrefixWeight P p u d *
          F (fun i ↦ u ⟨i.1, by omega⟩) (u ⟨L + 1, by omega⟩) =
        ∑ b ∈ act,
          (∑ a ∈ P₁, fiberPrefixWeight P p a b * F a b) *
            fiberBlockWeight P p π hπ y (L + 1) s b d := fun F ↦ by
    rw [hsum_split]
    have hterm : ∀ a ∈ P₁, ∀ v ∈ P₂,
        fiberPrefixWeight P p (concatWord a v) d *
            F (fun i ↦ concatWord a v ⟨i.1, by omega⟩) (concatWord a v ⟨L + 1, by omega⟩) =
          fiberPrefixWeight P p a (v 0) * F a (v 0) *
            fiberPrefixWeight P p v d := fun a _ v _ ↦ by
      rw [fiberPrefixWeight_concatWord,
        show (fun i : Fin (L + 1) ↦ concatWord a v ⟨i.1, by omega⟩) = a from
          funext fun i ↦ concatWord_left a v i,
        show concatWord a v ⟨L + 1, by omega⟩ = v 0 from concatWord_right a v 0]
      ring
    rw [Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun v hv ↦ hterm a ha v hv,
      Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := P₂) (t := act) (g := fun v ↦ v 0)
      (fun v hv ↦ show v 0 ∈ act from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2 0⟩)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinner : ∑ v ∈ P₂.filter (fun v ↦ v 0 = b),
          ∑ a ∈ P₁, fiberPrefixWeight P p a (v 0) * F a (v 0) * fiberPrefixWeight P p v d =
        ∑ v ∈ P₂.filter (fun v ↦ v 0 = b),
          ∑ a ∈ P₁, fiberPrefixWeight P p a b * F a b * fiberPrefixWeight P p v d :=
      Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    have hfilt : P₂.filter (fun v ↦ v 0 = b) = Finset.univ.filter (fun v : Fin (s + 1) → A ↦
        v 0 = b ∧ ∀ j : Fin (s + 1), v j ∈ activeFiberAlphabet π hπ y (L + 1 + j.1)) := by
      ext v; simp [P₂, and_comm]
    rw [hinner, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hfilt, fiberBlockWeight]
  have hD_eq : fiberPartitionFn P p π hπ y (r + k + s + 1) d =
      ∑ b ∈ act, fiberPartitionFn P p π hπ y (r + k) b *
        fiberBlockWeight P p π hπ y (r + k + 1) s b d := by
    have h0 := hsum_P2 (fun _ _ ↦ (1 : ℝ))
    simp only [mul_one, P₁, P₁₂, ← fiberPartitionFn_def, L] at h0
    simpa only [show r + k + s + 1 = r + k + s + 1 from rfl] using h0
  have hW_sum : ∑ b ∈ act, W b = 1 := by
    simp_rw [W, ← Finset.sum_div, ← hD_eq]; exact div_self hD_pos.ne'
  refine ⟨hW_nn, hW_sum, ?_⟩
  have hL_eq : r + (k + s + 1) = L + s + 1 := by omega
  have hnum : (∑ u ∈ P₁₂, fiberPrefixWeight P p u d *
        fiberRefVal f r (fun i ↦ u ⟨i.1, by omega⟩)) =
      ∑ b ∈ act,
        (∑ a ∈ P₁, fiberPrefixWeight P p a b * fiberRefVal f r (fun i ↦ a ⟨i.1, by omega⟩)) *
          fiberBlockWeight P p π hπ y (L + 1) s b d :=
    hsum_P2 (fun a _ ↦ fiberRefVal f r (fun i : Fin (r + 1) ↦ a ⟨i.1, by omega⟩))
  have hsum_lhs : fiberSummary P p π hπ y f r (k + s + 1) d =
      (∑ u ∈ P₁₂, fiberPrefixWeight P p u d *
        fiberRefVal f r (fun i : Fin (r + 1) ↦ u ⟨i.1, by omega⟩)) /
        fiberPartitionFn P p π hπ y (r + k + s + 1) d := by
    rw [fiberSummary, Finset.sum_div]
    let e_u : (Fin (r + (k + s + 1) + 1) → A) ≃ (Fin (L + s + 2) → A) :=
      { toFun := fun u i ↦ u ⟨i.1, by omega⟩
        invFun := fun w i ↦ w ⟨i.1, by omega⟩
        left_inv := fun _ ↦ funext fun _ ↦ rfl
        right_inv := fun _ ↦ funext fun _ ↦ rfl }
    refine Finset.sum_bij (fun u _ ↦ e_u u) ?_ (fun u₁ _ u₂ _ h ↦ e_u.injective h) ?_
      fun u _ ↦ ?_
    · intro u hu; rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, fun i ↦ hu.2 ⟨i.1, by omega⟩⟩
    · intro u hu; rw [Finset.mem_filter] at hu
      exact ⟨e_u.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ hu.2 ⟨i.1, by omega⟩⟩,
        e_u.apply_symm_apply u⟩
    · dsimp only [e_u, Equiv.coe_fn_mk]
      have hfw : fiberPrefixWeight P p (fun i : Fin (L + s + 2) ↦ u ⟨i.1, by omega⟩) d =
          fiberPrefixWeight P p u d := by
        simp only [fiberPrefixWeight_apply]
        congr 1
        · exact (Finset.prod_bij
            (fun (j : Fin (r + (k + s + 1))) _ ↦ (⟨j.1, by omega⟩ : Fin (L + s + 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun _ _ ↦ rfl).symm
        · congr 1; apply congrArg u; apply Fin.ext; dsimp [Fin.last]; omega
      rw [hfw, congrArg (fun n ↦ fiberPartitionFn P p π hπ y n d) (by omega : r + (k + s + 1) =
        r + k + s + 1)]
      exact div_mul_eq_mul_div _ _ _
  rw [hsum_lhs, hnum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  obtain ⟨xb, hxb, hxb_val⟩ := (Finset.mem_filter.mp hb).2
  have hZb_pos : 0 < fiberPartitionFn P p π hπ y (r + k) b := by
    rw [← hxb_val]; exact fiberPartitionFn_pos_of_mem hp_pos π hπ hxb
  rw [fiberSummary]
  have hfac :
      W b * ∑ u ∈ P₁, (fiberPrefixWeight P p u b / fiberPartitionFn P p π hπ y (r + k) b) *
        fiberRefVal f r (fun i ↦ u ⟨i.1, by omega⟩) =
      (∑ a ∈ P₁, fiberPrefixWeight P p a b * fiberRefVal f r (fun i ↦ a ⟨i.1, by omega⟩)) *
        fiberBlockWeight P p π hπ y (L + 1) s b d /
        fiberPartitionFn P p π hπ y (r + k + s + 1) d := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    dsimp only [W, L]
    field_simp [hZb_pos.ne', hD_pos.ne']
  exact hfac.symm

private lemma fiberSummary_min_max_step {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T')
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (r k s : ℕ) :
    let actk := @Finset.filter A (fun b ↦ b ∈ activeFiberAlphabet π hπ y (r + k + 1))
      (Classical.decPred _) Finset.univ
    let actks := @Finset.filter A (fun d ↦ d ∈ activeFiberAlphabet π hπ y (r + k + s + 2))
      (Classical.decPred _) Finset.univ
    have hnek : actk.Nonempty := by
      classical
      obtain ⟨b, hb⟩ := nonempty_activeFiberAlphabet_of_surjective hsurj y (r + k + 1)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    ∀ d ∈ actks,
      actk.inf' hnek (fiberSummary P p π hπ y f r k) ≤ fiberSummary P p π hπ y f r (k + s + 1) d ∧
        fiberSummary P p π hπ y f r (k + s + 1) d ≤
          actk.sup' hnek (fiberSummary P p π hπ y f r k) := by
  classical
  intro actk actks hnek d hd
  have hd' : d ∈ activeFiberAlphabet π hπ y (r + k + s + 2) := (Finset.mem_filter.mp hd).2
  obtain ⟨hW_nn, hW_sum, hEq⟩ := fiberBlockWeight_expansion hp_pos π hπ y f r k s hd'
  have hlo : ∀ b ∈ actk, actk.inf' hnek (fiberSummary P p π hπ y f r k) ≤
      fiberSummary P p π hπ y f r k b := fun b hb ↦ Finset.inf'_le _ hb
  have hhi : ∀ b ∈ actk, fiberSummary P p π hπ y f r k b ≤
      actk.sup' hnek (fiberSummary P p π hπ y f r k) := fun b hb ↦ Finset.le_sup' _ hb
  rw [hEq]
  constructor
  · calc actk.inf' hnek (fiberSummary P p π hπ y f r k)
        = (∑ b ∈ actk, _) * actk.inf' hnek (fiberSummary P p π hπ y f r k) := by
          rw [hW_sum, one_mul]
      _ = ∑ b ∈ actk, _ * actk.inf' hnek (fiberSummary P p π hπ y f r k) := Finset.sum_mul _ _ _
      _ ≤ ∑ b ∈ actk, _ * fiberSummary P p π hπ y f r k b :=
          Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hlo b hb) (hW_nn b hb)
  · calc ∑ b ∈ actk, _ * fiberSummary P p π hπ y f r k b
        ≤ ∑ b ∈ actk, _ * actk.sup' hnek (fiberSummary P p π hπ y f r k) :=
          Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (hhi b hb) (hW_nn b hb)
      _ = (∑ b ∈ actk, _) * actk.sup' hnek (fiberSummary P p π hπ y f r k) :=
          (Finset.sum_mul _ _ _).symm
      _ = actk.sup' hnek (fiberSummary P p π hπ y f r k) := by rw [hW_sum, one_mul]

private lemma fiberSummary_min_max_le {A B : Type*} [Fintype A] [DecidableEq A]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T')
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (r k k' : ℕ) (hkk' : k ≤ k') :
    let actk := @Finset.filter A (fun b ↦ b ∈ activeFiberAlphabet π hπ y (r + k + 1))
      (Classical.decPred _) Finset.univ
    let actk' := @Finset.filter A (fun d ↦ d ∈ activeFiberAlphabet π hπ y (r + k' + 1))
      (Classical.decPred _) Finset.univ
    have hnek : actk.Nonempty := by
      classical
      obtain ⟨b, hb⟩ := nonempty_activeFiberAlphabet_of_surjective hsurj y (r + k + 1)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    ∀ d ∈ actk',
      actk.inf' hnek (fiberSummary P p π hπ y f r k) ≤ fiberSummary P p π hπ y f r k' d ∧
        fiberSummary P p π hπ y f r k' d ≤
          actk.sup' hnek (fiberSummary P p π hπ y f r k) := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  clear hkk'
  intro actk actk' hnek d hd
  rcases j with _ | s
  · dsimp only [actk'] at hd
    rw [Nat.add_zero] at hd ⊢
    exact ⟨Finset.inf'_le _ hd, Finset.le_sup' _ hd⟩
  · have hd' : d ∈ Finset.univ.filter
        fun d : A ↦ d ∈ activeFiberAlphabet π hπ y (r + k + s + 2) := by
      dsimp only [actk'] at hd
      rwa [show r + k + s + 2 = r + (k + (s + 1)) + 1 by omega]
    have hs := fiberSummary_min_max_step hp_pos π hπ hsurj y f r k s d hd'
    rwa [show k + (s + 1) = k + s + 1 by omega]

private lemma fiberSummary_contraction_step {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T')
    (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (r k m : ℕ)
    (hm : ∀ (a : ↥(activeFiberAlphabet π hπ y (r + k + 1)))
        (d : ↥(activeFiberAlphabet π hπ y (r + k + 1 + m + 1))),
      0 < nonhomogMatrixProd (activeFiberMatrixSeq π hπ y) (r + k + 1) m a d) :
    let actk := @Finset.filter A (fun b ↦ b ∈ activeFiberAlphabet π hπ y (r + k + 1))
      (Classical.decPred _) Finset.univ
    let actkm := @Finset.filter A (fun d ↦ d ∈ activeFiberAlphabet π hπ y (r + k + m + 2))
      (Classical.decPred _) Finset.univ
    have hnek : actk.Nonempty := by
      classical
      obtain ⟨b, hb⟩ := nonempty_activeFiberAlphabet_of_surjective hsurj y (r + k + 1)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    have hnekm : actkm.Nonempty := by
      classical
      obtain ⟨d, hd⟩ := nonempty_activeFiberAlphabet_of_surjective hsurj y (r + k + m + 2)
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    actkm.sup' hnekm (fiberSummary P p π hπ y f r (k + m + 1)) -
        actkm.inf' hnekm (fiberSummary P p π hπ y f r (k + m + 1)) ≤
      (1 - minBackwardRatio P p ^ (m + 1)) *
        (actk.sup' hnek (fiberSummary P p π hπ y f r k) -
          actk.inf' hnek (fiberSummary P p π hπ y f r k)) := by
  classical
  intro actk actkm hnek hnekm
  let δ : ℝ := minBackwardRatio P p ^ (m + 1)
  let h := fiberSummary P p π hπ y f r k
  let sup_k := actk.sup' hnek h
  let inf_k := actk.inf' hnek h
  let S_k : ℝ := ∑ b ∈ actk, fiberPartitionFn P p π hπ y (r + k) b
  have hS_pos : 0 < S_k := Finset.sum_pos (fun b hb ↦ by
    have hb' : b ∈ activeFiberAlphabet π hπ y (r + k + 1) := (Finset.mem_filter.mp hb).2
    obtain ⟨xb, hxb, hxb_val⟩ := hb'
    rw [← hxb_val]
    exact fiberPartitionFn_pos_of_mem hp_pos π hπ hxb) hnek
  let ν : A → ℝ := fun b ↦ fiberPartitionFn P p π hπ y (r + k) b / S_k
  have hν_nn : ∀ b ∈ actk, 0 ≤ ν b := fun b _ ↦
    div_nonneg (fiberPartitionFn_nonneg P p π hπ y (r + k) b) hS_pos.le
  have hν_sum : ∑ b ∈ actk, ν b = 1 := by
    simp_rw [ν, ← Finset.sum_div]; exact div_self hS_pos.ne'
  let hBar : ℝ := ∑ b ∈ actk, ν b * h b
  have hM_bounds : ∀ d ∈ actkm, ∀ b ∈ actk,
      δ ≤ fiberBlockWeight P p π hπ y (r + k + 1) m b d ∧
        fiberBlockWeight P p π hπ y (r + k + 1) m b d ≤ 1 := fun d hd b hb ↦ by
    refine ⟨?_, fiberBlockWeight_le_one hp_inv hp_pos π hπ y (r + k + 1) m b d⟩
    have hb' : b ∈ activeFiberAlphabet π hπ y (r + k + 1) := (Finset.mem_filter.mp hb).2
    have hd' : d ∈ activeFiberAlphabet π hπ y (r + k + m + 2) := (Finset.mem_filter.mp hd).2
    have hpos := hm ⟨b, hb'⟩ ⟨d, by rw [show r + k + 1 + m + 1 = r + k + m + 2 by omega]; exact hd'⟩
    rw [nonhomogMatrixProd_pos_iff_exists_one_path (fun n u v ↦ by
      rw [activeFiberMatrixSeq_apply]; split_ifs <;> simp)] at hpos
    obtain ⟨path, hp0, hplast, hpstep⟩ := hpos
    let v : Fin (m + 1) → A := fun j ↦ (path j.castSucc).1
    have hv_mem : v ∈ Finset.univ.filter (fun v : Fin (m + 1) → A ↦
        v 0 = b ∧ ∀ j : Fin (m + 1), v j ∈ activeFiberAlphabet π hπ y (r + k + 1 + j.1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        congrArg Subtype.val hp0, fun j ↦ (path j.castSucc).2⟩
    have hv_mw : IsMarkovWord P.val.supportRel v := fun j ↦
      activeFiberMatrixSeq_eq_one_iff.mp (hpstep j.castSucc)
    have hvd : P.val.supportRel (v (Fin.last m)) d := by
      have hl := activeFiberMatrixSeq_eq_one_iff.mp (hpstep (Fin.last m))
      change P.val.supportRel (path (Fin.last m).castSucc).1 (path (Fin.last (m + 1))).1 at hl
      rwa [hplast] at hl
    exact (prod_ge_pow_of_isMarkovWord hv_mw hvd).trans
      (Finset.single_le_sum (fun u _ ↦ fiberPrefixWeight_nonneg P p u d) hv_mem)
  have hdiff_bound : ∀ d ∈ actkm,
      (1 - δ) * inf_k ≤ fiberSummary P p π hπ y f r (k + m + 1) d - δ * hBar ∧
        fiberSummary P p π hπ y f r (k + m + 1) d - δ * hBar ≤ (1 - δ) * sup_k := fun d hd ↦ by
    have hd' : d ∈ activeFiberAlphabet π hπ y (r + k + m + 2) := (Finset.mem_filter.mp hd).2
    obtain ⟨_, hW_sum, hEq⟩ := fiberBlockWeight_expansion hp_pos π hπ y f r k m hd'
    let Z_d := fiberPartitionFn P p π hπ y (r + k + m + 1) d
    let W : A → ℝ := fun b ↦
      fiberPartitionFn P p π hπ y (r + k) b *
        fiberBlockWeight P p π hπ y (r + k + 1) m b d / Z_d
    have hZ_d_le : Z_d ≤ S_k := by
      have h0 := fiberBlockWeight_expansion hp_pos π hπ y f r k m hd'
      have hD_eq : Z_d = ∑ b ∈ actk, fiberPartitionFn P p π hπ y (r + k) b *
          fiberBlockWeight P p π hπ y (r + k + 1) m b d := by
        have hsum1 := h0.2.1
        obtain ⟨xd, hxd, hxd_val⟩ := hd'
        have hZp : 0 < Z_d := by
          dsimp only [Z_d]; rw [← hxd_val]; exact fiberPartitionFn_pos_of_mem hp_pos π hπ hxd
        dsimp only at hsum1
        simp only [← Finset.sum_div] at hsum1
        exact (div_eq_one_iff_eq hZp.ne').mp hsum1 |>.symm
      rw [hD_eq]
      exact Finset.sum_le_sum fun b hb ↦ mul_le_of_le_one_right
        (fiberPartitionFn_nonneg P p π hπ y (r + k) b) (hM_bounds d hd b hb).2
    have hminor : ∀ b ∈ actk, δ * ν b ≤ W b := fun b hb ↦ by
      dsimp only [W, ν]
      have hZp : 0 < Z_d := by
        obtain ⟨xd, hxd, hxd_val⟩ := hd'
        dsimp only [Z_d]; rw [← hxd_val]; exact fiberPartitionFn_pos_of_mem hp_pos π hπ hxd
      calc δ * (fiberPartitionFn P p π hπ y (r + k) b / S_k)
          = fiberPartitionFn P p π hπ y (r + k) b * δ / S_k := by ring
        _ ≤ fiberPartitionFn P p π hπ y (r + k) b *
              fiberBlockWeight P p π hπ y (r + k + 1) m b d / S_k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM_bounds d hd b hb).1
              (fiberPartitionFn_nonneg P p π hπ y (r + k) b)) hS_pos.le
        _ ≤ fiberPartitionFn P p π hπ y (r + k) b *
              fiberBlockWeight P p π hπ y (r + k + 1) m b d / Z_d :=
            div_le_div_of_nonneg_left (mul_nonneg (fiberPartitionFn_nonneg P p π hπ y (r + k) b)
              (fiberBlockWeight_nonneg P p π hπ y (r + k + 1) m b d)) hZp hZ_d_le
    have hrem_sum : ∑ b ∈ actk, (W b - δ * ν b) = 1 - δ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hW_sum, hν_sum, mul_one]
    have hsplit : fiberSummary P p π hπ y f r (k + m + 1) d - δ * hBar =
        ∑ b ∈ actk, (W b - δ * ν b) * h b := by
      dsimp only [hBar]
      rw [hEq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by dsimp only [W]; ring
    rw [hsplit]
    constructor
    · calc (1 - δ) * inf_k = (∑ b ∈ actk, (W b - δ * ν b)) * inf_k := by rw [hrem_sum]
        _ = ∑ b ∈ actk, (W b - δ * ν b) * inf_k := Finset.sum_mul _ _ _
        _ ≤ ∑ b ∈ actk, (W b - δ * ν b) * h b :=
            Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le _ hb)
              (sub_nonneg.mpr (hminor b hb))
    · calc ∑ b ∈ actk, (W b - δ * ν b) * h b
          ≤ ∑ b ∈ actk, (W b - δ * ν b) * sup_k :=
            Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' _ hb)
              (sub_nonneg.mpr (hminor b hb))
        _ = (∑ b ∈ actk, (W b - δ * ν b)) * sup_k := (Finset.sum_mul _ _ _).symm
        _ = (1 - δ) * sup_k := by rw [hrem_sum]
  obtain ⟨d_max, hd_max, h_max_eq⟩ := actkm.exists_mem_eq_sup' hnekm
    (fiberSummary P p π hπ y f r (k + m + 1))
  obtain ⟨d_min, hd_min, h_min_eq⟩ := actkm.exists_mem_eq_inf' hnekm
    (fiberSummary P p π hπ y f r (k + m + 1))
  have h1 := (hdiff_bound d_max hd_max).2
  have h2 := (hdiff_bound d_min hd_min).1
  linarith [h_max_eq, h_min_eq]

/-- **Uniform Doeblin contraction for `fiberAveragingOp`**: under fibre mixing and a stationary
positive PMF `p`, there exist a uniform lag `m` and contraction factor `θ ∈ (0, 1)` such that for
every base sequence `y`, bounded observable `f`, horizon `r`, and `k ≤ k'`, the values
`P_{r+k}^y f x` and `P_{r+k'}^y f x'` on the fibre over `y` differ by at most
`2 * oneSidedVar (r + 1) f + 2 * M * θ ^ (k / (m + 1))`. -/
theorem exists_contraction_fiberAveragingOp {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {T' : B → B → Prop}
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    ∃ (m : ℕ) (θ : ℝ), θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (y : OneSidedMarkovSpace T') (f : OneSidedMarkovSpace P.val.supportRel → ℝ) (M : ℝ),
        0 ≤ M → (∀ x, |f x| ≤ M) → ∀ (r k k' : ℕ), k ≤ k' →
          ∀ x x' : OneSidedMarkovSpace P.val.supportRel,
            x ∈ oneSidedFactorFiber π hπ y → x' ∈ oneSidedFactorFiber π hπ y →
              |fiberAveragingOp P p π hπ y (r + k') f x' -
                fiberAveragingOp P p π hπ y (r + k) f x| ≤
                  2 * oneSidedVar (r + 1) f + 2 * M * θ ^ (k / (m + 1)) := by
  classical
  obtain ⟨m, hm_pos, -⟩ := exists_uniform_nonhomogTransitivityIndex_le hmix
  let qMin := minBackwardRatio P p
  have hq_pos : 0 < qMin := minBackwardRatio_pos hp_pos
  have hq_le : qMin ≤ 1 := minBackwardRatio_le_one hp_inv hp_pos
  let δ : ℝ := qMin ^ (m + 1)
  have hδ_pos : 0 < δ := pow_pos hq_pos (m + 1)
  have hδ_le : δ ≤ 1 := pow_le_one₀ hq_pos.le hq_le
  let θ : ℝ := max (1 / 2 : ℝ) (1 - δ)
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  refine ⟨m, θ, hθ_mem, fun y f M hM hf r k k' hkk' x x' hx hx' ↦ ?_⟩
  let act := fun t : ℕ ↦ Finset.univ.filter fun b : A ↦ b ∈ activeFiberAlphabet π hπ y (r + t + 1)
  have hne : ∀ t : ℕ, (act t).Nonempty := fun t ↦ by
    obtain ⟨b, hb⟩ := nonempty_activeFiberAlphabet_of_surjective hsurj y (r + t + 1)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let osc := fun t : ℕ ↦ (act t).sup' (hne t) (fiberSummary P p π hπ y f r t) -
    (act t).inf' (hne t) (fiberSummary P p π hπ y f r t)
  have hosc_anti : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → osc t₂ ≤ osc t₁ := fun t₁ t₂ ht ↦ by
    obtain ⟨d_max, hd_max, h_max⟩ := (act t₂).exists_mem_eq_sup' (hne t₂)
      (fiberSummary P p π hπ y f r t₂)
    obtain ⟨d_min, hd_min, h_min⟩ := (act t₂).exists_mem_eq_inf' (hne t₂)
      (fiberSummary P p π hπ y f r t₂)
    have hb₁ := fiberSummary_min_max_le hp_pos π hπ hsurj y f r t₁ t₂ ht d_max hd_max
    have hb₂ := fiberSummary_min_max_le hp_pos π hπ hsurj y f r t₁ t₂ ht d_min hd_min
    dsimp only [osc, act] at hb₁ hb₂ ⊢; linarith
  have hosc_step : ∀ t : ℕ, osc (t + m + 1) ≤ θ * osc t := fun t ↦ by
    have hstep := fiberSummary_contraction_step hp_inv hp_pos π hπ hsurj y f r t m
      (fun a d ↦ hm_pos y (r + t + 1) a d)
    have hosc_nn : 0 ≤ osc t := by
      obtain ⟨b, hb⟩ := hne t
      have h1 := Finset.inf'_le (fiberSummary P p π hπ y f r t) hb
      have h2 := Finset.le_sup' (fiberSummary P p π hπ y f r t) hb
      dsimp only [osc]; linarith
    simpa [osc, act, add_assoc] using
      hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hosc_nn)
  have hosc_blocks : ∀ q : ℕ, osc (q * (m + 1)) ≤ θ ^ q * osc 0 := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc]
      calc osc (q * (m + 1) + m + 1)
          ≤ θ * osc (q * (m + 1)) := hosc_step (q * (m + 1))
        _ ≤ θ * (θ ^ q * osc 0) := mul_le_mul_of_nonneg_left ih hθ_mem.1.le
        _ = θ ^ (q + 1) * osc 0 := by rw [pow_succ', mul_assoc]
  have hosc_0 : osc 0 ≤ 2 * M := by
    obtain ⟨b₁, hb₁, h1⟩ := (act 0).exists_mem_eq_sup' (hne 0) (fiberSummary P p π hπ y f r 0)
    obtain ⟨b₂, hb₂, h2⟩ := (act 0).exists_mem_eq_inf' (hne 0) (fiberSummary P p π hπ y f r 0)
    have hab₁ := abs_fiberSummary_le hp_pos π hπ hM hf r 0 (Finset.mem_filter.mp hb₁).2
    have hab₂ := abs_fiberSummary_le hp_pos π hπ hM hf r 0 (Finset.mem_filter.mp hb₂).2
    dsimp only [osc]; linarith [(abs_le.mp hab₁).2, (abs_le.mp hab₂).1]
  have hosc_k : osc k ≤ 2 * M * θ ^ (k / (m + 1)) := by
    calc osc k ≤ osc ((k / (m + 1)) * (m + 1)) :=
          hosc_anti _ _ (Nat.div_mul_le_self k (m + 1))
      _ ≤ θ ^ (k / (m + 1)) * osc 0 := hosc_blocks (k / (m + 1))
      _ ≤ θ ^ (k / (m + 1)) * (2 * M) :=
          mul_le_mul_of_nonneg_left hosc_0 (pow_nonneg hθ_mem.1.le _)
      _ = 2 * M * θ ^ (k / (m + 1)) := mul_comm _ _
  have h_sum_diff : |fiberSummary P p π hπ y f r k' (x'.1 (r + k' + 1)) -
      fiberSummary P p π hπ y f r k (x.1 (r + k + 1))| ≤ osc k := by
    have hx_mem : x.1 (r + k + 1) ∈ act k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
    have hx'_mem : x'.1 (r + k' + 1) ∈ act k' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hx', rfl⟩
    have hb_x' := fiberSummary_min_max_le hp_pos π hπ hsurj y f r k k' hkk' _ hx'_mem
    have hb_x_lo := Finset.inf'_le (fiberSummary P p π hπ y f r k) hx_mem
    have hb_x_hi := Finset.le_sup' (fiberSummary P p π hπ y f r k) hx_mem
    dsimp only [osc, act] at hb_x' ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he1 := abs_fiberAveragingOp_sub_fiberSummary_le hp_pos π hπ hf r k hx
  have he2 := abs_fiberAveragingOp_sub_fiberSummary_le hp_pos π hπ hf r k' hx'
  have htri : |fiberAveragingOp P p π hπ y (r + k') f x' -
      fiberAveragingOp P p π hπ y (r + k) f x| ≤
      |fiberAveragingOp P p π hπ y (r + k') f x' -
        fiberSummary P p π hπ y f r k' (x'.1 (r + k' + 1))| +
      |fiberSummary P p π hπ y f r k' (x'.1 (r + k' + 1)) -
        fiberSummary P p π hπ y f r k (x.1 (r + k + 1))| +
      |fiberSummary P p π hπ y f r k (x.1 (r + k + 1)) -
        fiberAveragingOp P p π hπ y (r + k) f x| := by
    linarith [abs_sub_le (fiberAveragingOp P p π hπ y (r + k') f x')
        (fiberSummary P p π hπ y f r k' (x'.1 (r + k' + 1)))
        (fiberAveragingOp P p π hπ y (r + k) f x),
      abs_sub_le (fiberSummary P p π hπ y f r k' (x'.1 (r + k' + 1)))
        (fiberSummary P p π hπ y f r k (x.1 (r + k + 1)))
        (fiberAveragingOp P p π hπ y (r + k) f x)]
  rw [abs_sub_comm (fiberSummary P p π hπ y f r k (x.1 (r + k + 1)))
    (fiberAveragingOp P p π hπ y (r + k) f x)] at htri
  linarith

end UniformDoeblinContraction

/-! ### 2. Fan–Pollicott Corollary 4.5 (`§4.2`, `\eqref{convergencefibre}`) -/

section FanPollicottEquilibrium

section FunctionalAndMeasure
variable {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}

private noncomputable def fiberSamplePoint {P : _root_.Matrix.rowStochastic ℝ≥0 A} (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T') :
    OneSidedMarkovSpace P.val.supportRel := (hsurj y).choose

private lemma fiberSamplePoint_mem {P : _root_.Matrix.rowStochastic ℝ≥0 A} (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (y : OneSidedMarkovSpace T') :
    fiberSamplePoint π hπ hsurj y ∈ oneSidedFactorFiber π hπ y := (hsurj y).choose_spec

variable [Nonempty A] [TopologicalSpace A]
  [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

private lemma tendsto_fiberAveragingOp_cauchy (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ (n n' : ℕ), N ≤ n → n ≤ n' → ∀ (y : OneSidedMarkovSpace T')
      (x x' : OneSidedMarkovSpace P.val.supportRel),
      x ∈ oneSidedFactorFiber π hπ y → x' ∈ oneSidedFactorFiber π hπ y →
        |fiberAveragingOp P p π hπ y n' f x' - fiberAveragingOp P p π hπ y n f x| < ε := by
  obtain ⟨m, θ, hθ_mem, hcontr⟩ :=
    exists_contraction_fiberAveragingOp P p hp_inv hp_pos π hπ hsurj hmix
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hfM : ∀ x, |f x| ≤ M := fun x ↦ (Real.norm_eq_abs (f x) ▸ hM₀ x (mem_univ x)).trans
    (le_max_left M₀ 0)
  intro ε hε
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp
    (tendsto_oneSidedVar_zero_of_continuous f.continuous)) (ε / 4) (by linarith)
  have hvar : 2 * oneSidedVar (R + 1) f < ε / 2 := by
    have h1 := hR (R + 1) (Nat.le_succ R)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (oneSidedVar_nonneg (R + 1) f)] at h1
    linarith
  have hpow : Tendsto (fun k : ℕ ↦ 2 * M * θ ^ (k / (m + 1))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ k / (m + 1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (m + 1), fun k hk ↦
        (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr hk⟩
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_mem.1.le hθ_mem.2).comp hdiv
    simpa [mul_zero] using tendsto_const_nhds.mul h0
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by linarith)
  refine ⟨R + K, fun n n' hRn hnn' y x x' hx hx' ↦ ?_⟩
  have hK' := hK (n - R) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hM)
    (pow_nonneg hθ_mem.1.le _))] at hK'
  have hcb := hcontr y f M hM hfM R (n - R) (n' - R) (by omega) x x' hx hx'
  rw [show R + (n' - R) = n' by omega, show R + (n - R) = n by omega] at hcb
  linarith

private lemma exists_limit_fiberAveragingOp (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∃ L : ℝ, Tendsto (fun n ↦ fiberAveragingOp P p π hπ y n f (fiberSamplePoint π hπ hsurj y))
      atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_cauchy P p hp_inv hp_pos π hπ hsurj hmix f ε hε
  refine ⟨N, fun n hn n' hn' ↦ ?_⟩
  rcases le_total n n' with hle | hle
  · rw [Real.dist_eq, abs_sub_comm]
    exact hN n n' hn hle y _ _ (fiberSamplePoint_mem π hπ hsurj y)
      (fiberSamplePoint_mem π hπ hsurj y)
  · rw [Real.dist_eq]
    exact hN n' n hn' hle y _ _ (fiberSamplePoint_mem π hπ hsurj y)
      (fiberSamplePoint_mem π hπ hsurj y)

/-- The non-homogeneous fibre equilibrium linear functional on `C(Ω, ℝ)` obtained as the uniform
limit of `fiberAveragingOp P p π hπ y n f x` as `n → ∞`
(`main.tex` `\eqref{convergencefibre}`). -/
noncomputable def fiberEquilibriumFunctional (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) : ℝ :=
  (exists_limit_fiberAveragingOp P p hp_inv hp_pos π hπ hsurj hmix y f).choose

private lemma tendsto_fiberAveragingOp_sample (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    Tendsto (fun n ↦ fiberAveragingOp P p π hπ y n f (fiberSamplePoint π hπ hsurj y))
      atTop (𝓝 (fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y f)) :=
  (exists_limit_fiberAveragingOp P p hp_inv hp_pos π hπ hsurj hmix y f).choose_spec

private noncomputable def fiberEquilibriumPositiveLinearMap
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    C_c(OneSidedMarkovSpace P.val.supportRel, ℝ) →ₚ[ℝ] ℝ where
  toFun f := fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y f.toContinuousMap
  map_add' f g := by
    have hf := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y
      f.toContinuousMap
    have hg := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y
      g.toContinuousMap
    have hfg := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y
      (f + g).toContinuousMap
    have hsum : (fun n ↦ fiberAveragingOp P p π hπ y n (f + g).toContinuousMap
        (fiberSamplePoint π hπ hsurj y)) =
        fun n ↦ fiberAveragingOp P p π hπ y n f.toContinuousMap (fiberSamplePoint π hπ hsurj y) +
          fiberAveragingOp P p π hπ y n g.toContinuousMap (fiberSamplePoint π hπ hsurj y) :=
      funext fun n ↦ fiberAveragingOp_add P p π hπ y n f.toContinuousMap g.toContinuousMap _
    rw [hsum] at hfg
    exact tendsto_nhds_unique hfg (hf.add hg)
  map_smul' c f := by
    have hf := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y
      f.toContinuousMap
    have hcf := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y
      (c • f).toContinuousMap
    have hsmul : (fun n ↦ fiberAveragingOp P p π hπ y n (c • f).toContinuousMap
        (fiberSamplePoint π hπ hsurj y)) =
        fun n ↦ c * fiberAveragingOp P p π hπ y n f.toContinuousMap
          (fiberSamplePoint π hπ hsurj y) :=
      funext fun n ↦ fiberAveragingOp_smul P p π hπ y n c f.toContinuousMap _
    rw [hsmul] at hcf
    exact tendsto_nhds_unique hcf (hf.const_mul c)
  monotone' f g hfg := le_of_tendsto_of_tendsto
    (tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y f.toContinuousMap)
    (tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y g.toContinuousMap)
    (Eventually.of_forall fun n ↦ fiberAveragingOp_mono P p π hπ y n hfg _)

/-- The unique non-homogeneous equilibrium state `μ^y` on `OneSidedMarkovSpace P.val.supportRel`
associated with `G^y`, constructed via Riesz–Markov–Kakutani representation
(`main.tex` Corollary 4.5). -/
noncomputable def fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    Measure (OneSidedMarkovSpace P.val.supportRel) :=
  RealRMK.rieszMeasure
    (fiberEquilibriumPositiveLinearMap P p hp_inv hp_pos π hπ hsurj hmix y)

/-- Integration of any continuous observable against `fiberEquilibriumMeasure` evaluates
`fiberEquilibriumFunctional`. -/
theorem integral_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∫ x, f x ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y) =
      fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y f := by
  let fc : C_c(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨f, HasCompactSupport.of_compactSpace f⟩
  exact RealRMK.integral_rieszMeasure
    (fiberEquilibriumPositiveLinearMap P p hp_inv hp_pos π hπ hsurj hmix y) fc

/-- **Uniform convergence (`main.tex` `\eqref{convergencefibre}`, line 710)**: for every
continuous `f : C(Ω, ℝ)`, `P_n^y f x → ∫ f dμ^y` uniformly in `n`, `y`, and `x ∈ Ω_y`. -/
theorem tendsto_fiberAveragingOp_uniform (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ (y : OneSidedMarkovSpace T')
      (x : OneSidedMarkovSpace P.val.supportRel), x ∈ oneSidedFactorFiber π hπ y →
        |fiberAveragingOp P p π hπ y n f x -
          ∫ z, f z ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y)| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_cauchy P p hp_inv hp_pos π hπ hsurj hmix f
    (ε / 2) (by linarith)
  refine ⟨N, fun n hn y x hx ↦ ?_⟩
  rw [integral_fiberEquilibriumMeasure]
  have hlim := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y f
  have hle : |fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y f -
      fiberAveragingOp P p π hπ y n f x| ≤ ε / 2 := by
    have hcont : Continuous fun t : ℝ ↦ |t - fiberAveragingOp P p π hπ y n f x| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
      (eventually_atTop.mpr ⟨n, fun n' hn' ↦
        (hN n n' hn hn' y x (fiberSamplePoint π hπ hsurj y) hx
          (fiberSamplePoint_mem π hπ hsurj y)).le⟩)
  rw [abs_sub_comm] at hle
  linarith

/-- Each `fiberEquilibriumMeasure` is a Borel probability measure. -/
theorem isProbabilityMeasure_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    IsProbabilityMeasure (fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y) := by
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
  have _ : IsFiniteMeasure μy := by dsimp [μy, fiberEquilibriumMeasure]; infer_instance
  have hlim := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y 1
  have hconst : (fun n ↦ fiberAveragingOp P p π hπ y n (1 : C(_, ℝ))
      (fiberSamplePoint π hπ hsurj y)) = fun _ ↦ 1 :=
    funext fun n ↦ fiberAveragingOp_one hp_pos π hπ n (fiberSamplePoint_mem π hπ hsurj y)
  rw [hconst] at hlim
  have hreal : μy.real Set.univ = 1 := by
    calc μy.real Set.univ
        = ∫ _ : OneSidedMarkovSpace P.val.supportRel, (1 : ℝ) ∂μy := by simp
      _ = fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y 1 :=
          integral_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y 1
      _ = 1 := (tendsto_nhds_unique hlim tendsto_const_nhds)
  refine ⟨(ENNReal.toReal_eq_one_iff (μy Set.univ)).mp ?_⟩
  simpa [Measure.real] using hreal

/-- Each `fiberEquilibriumMeasure` is supported on the fibre `oneSidedFactorFiber π hπ y`. -/
theorem fiberEquilibriumMeasure_compl_eq_zero (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
      (oneSidedFactorFiber π hπ y)ᶜ = 0 := by
  classical
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
  have _ := isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
  have hcompl : (oneSidedFactorFiber π hπ y)ᶜ =
      ⋃ k : ℕ, {x : OneSidedMarkovSpace P.val.supportRel | π (x.1 k) ≠ y.1 k} := by
    ext x; simp [mem_oneSidedFactorFiber_iff]
  rw [hcompl, measure_iUnion_null_iff]; intro k
  let E : Set (OneSidedMarkovSpace P.val.supportRel) := {x | π (x.1 k) ≠ y.1 k}
  have hE_clopen : IsClopen E :=
    (isClopen_discrete {a : A | π a ≠ y.1 k}).preimage
      ((continuous_apply k).comp continuous_subtype_val)
  let fE : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨E.indicator (fun _ ↦ (1 : ℝ)), continuous_indicator_of_isClopen hE_clopen⟩
  have hP0 : ∀ n : ℕ, fiberAveragingOp P p π hπ y n fE (fiberSamplePoint π hπ hsurj y) = 0 :=
    fun n ↦ by
      rw [fiberAveragingOp_def]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha_mem := Finset.mem_filter.mp ha
      have hsp := fiberSplice_mem_oneSidedFactorFiber (fiberSamplePoint_mem π hπ hsurj y)
        ha_mem.2.2.1 ha_mem.2.2.2 fun i ↦ by
          obtain ⟨z, hz, hzi⟩ := ha_mem.2.1 i
          rw [← hzi, mem_oneSidedFactorFiber_iff.mp hz i.1]
      have hnotE : fiberSplice n a (fiberSamplePoint π hπ hsurj y) ∉ E := by
        simpa [E] using mem_oneSidedFactorFiber_iff.mp hsp k
      simp [fE, Set.indicator_of_notMem hnotE]
  have hlim := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y fE
  simp_rw [hP0] at hlim
  have hf0 : fiberEquilibriumFunctional P p hp_inv hp_pos π hπ hsurj hmix y fE = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  have hint0 : μy.real E = 0 := by
    rw [← integral_indicator_one hE_clopen.isOpen.measurableSet]
    exact (integral_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y fE).trans hf0
  by_contra hne
  exact (ENNReal.toReal_pos hne (measure_ne_top μy E)).ne' hint0

/-- `fiberEquilibriumMeasure` is a non-homogeneous fibre equilibrium state (`main.tex` line 694).
-/
theorem isFibreEquilibriumState_fiberEquilibriumMeasure (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    IsFibreEquilibriumState P p π hπ y
      (fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y) := by
  refine ⟨isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y,
    fiberEquilibriumMeasure_compl_eq_zero P p hp_inv hp_pos π hπ hsurj hmix y, fun n f ↦ ?_⟩
  let g : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨fiberAveragingOp P p π hπ y n f, continuous_fiberAveragingOp P p π hπ y n f.continuous⟩
  change ∫ x, g x ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y) =
    ∫ x, f x ∂(fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y)
  rw [integral_fiberEquilibriumMeasure, integral_fiberEquilibriumMeasure]
  have hg := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y g
  have hf := tendsto_fiberAveragingOp_sample P p hp_inv hp_pos π hπ hsurj hmix y f
  have hev : ∀ k ≥ n,
      fiberAveragingOp P p π hπ y k g (fiberSamplePoint π hπ hsurj y) =
        fiberAveragingOp P p π hπ y k f (fiberSamplePoint π hπ hsurj y) := fun k hnk ↦
    fiberAveragingOp_comp_of_le hp_pos π hπ hnk f (fiberSamplePoint_mem π hπ hsurj y)
  exact tendsto_nhds_unique (hg.congr' (eventually_atTop.mpr ⟨n, hev⟩)) hf

/-- **Uniqueness of non-homogeneous equilibrium states (`main.tex` Corollary 4.5)**: any
`IsFibreEquilibriumState P p π hπ y μ'` equals `fiberEquilibriumMeasure`. -/
theorem IsFibreEquilibriumState.eq_fiberEquilibriumMeasure
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    {y : OneSidedMarkovSpace T'} {μ' : Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμ' : IsFibreEquilibriumState P p π hπ y μ') :
    μ' = fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y := by
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
  have _ := hμ'.isProbabilityMeasure
  have _ := isProbabilityMeasure_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix y
  have hint_eq : ∀ f : C(OneSidedMarkovSpace P.val.supportRel, ℝ),
      ∫ x, f x ∂μ' = ∫ x, f x ∂μy := fun f ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_fiberAveragingOp_uniform P p hp_inv hp_pos π hπ hsurj hmix f ε hε
    rw [← hμ'.integral_fiberAveragingOp N f]
    have hae : ∀ᵐ x ∂μ', |fiberAveragingOp P p π hπ y N f x - ∫ z, f z ∂μy| ≤ ε := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ'.fiber_compl_eq_zero] with x hx
      exact (hN N le_rfl y x (not_not.mp hx)).le
    have hcont_op : Continuous (fiberAveragingOp P p π hπ y N f) :=
      continuous_fiberAveragingOp P p π hπ y N f.continuous
    have hint1 : Integrable (fiberAveragingOp P p π hπ y N f) μ' :=
      hcont_op.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun _ : OneSidedMarkovSpace P.val.supportRel ↦ ∫ z, f z ∂μy) μ' :=
      integrable_const _
    calc dist (∫ x, fiberAveragingOp P p π hπ y N f x ∂μ') (∫ z, f z ∂μy)
        = |∫ x, (fiberAveragingOp P p π hπ y N f x - ∫ z, f z ∂μy) ∂μ'| := by
          rw [Real.dist_eq, integral_sub hint1 hint2, integral_const, smul_eq_mul,
            probReal_univ, one_mul]
      _ ≤ ∫ x, |fiberAveragingOp P p π hπ y N f x - ∫ z, f z ∂μy| ∂μ' :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : OneSidedMarkovSpace P.val.supportRel, ε ∂μ' :=
          integral_mono_ae (hint1.sub hint2).abs (integrable_const ε) hae
      _ = ε := by simp
  refine ext_of_generate_finite (oneSidedCylinders P.val.supportRel)
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders P.val.supportRel)
    (fun s hs ↦ ?_) (by simp)
  obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
  let f : C(OneSidedMarkovSpace P.val.supportRel, ℝ) :=
    ⟨(oneSidedCylinder P.val.supportRel w).indicator (fun _ ↦ (1 : ℝ)),
      continuous_indicator_of_isClopen (isClopen_oneSidedCylinder P.val.supportRel w)⟩
  have heq := hint_eq f
  change ∫ x, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂μ' =
      ∫ x, (oneSidedCylinder P.val.supportRel w).indicator
        (1 : OneSidedMarkovSpace P.val.supportRel → ℝ) x ∂μy at heq
  rw [integral_indicator_one (measurableSet_oneSidedCylinder _ _),
    integral_indicator_one (measurableSet_oneSidedCylinder _ _)] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ' _) (measure_ne_top μy _)).mp heq

/-- **Fan–Pollicott Corollary 4.5 (`main.tex`, lines 702–709)**: when every fibre
`activeFiberMatrixSeq π hπ y` is transitive (equivalently `IsFibreMixing π hπ`), each fibre `y`
admits a unique non-homogeneous equilibrium state `μ^y`, and `P_n^y f → ∫ f dμ^y` uniformly on
`Ω_y` and in `y`. -/
theorem existsUnique_isFibreEquilibriumState_of_isTransitiveNonhomogSFT
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    (htrans : ∀ y : OneSidedMarkovSpace T',
      IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y)) :
    (∀ y : OneSidedMarkovSpace T',
      ∃! μy : Measure (OneSidedMarkovSpace P.val.supportRel),
        IsFibreEquilibriumState P p π hπ y μy) ∧
    ∃ μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel),
      (∀ y, IsFibreEquilibriumState P p π hπ y (μy y)) ∧
      ∀ (f : C(OneSidedMarkovSpace P.val.supportRel, ℝ)) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ n ≥ N, ∀ (y : OneSidedMarkovSpace T')
          (x : OneSidedMarkovSpace P.val.supportRel), x ∈ oneSidedFactorFiber π hπ y →
            |fiberAveragingOp P p π hπ y n f x - ∫ z, f z ∂(μy y)| < ε := by
  have hmix : IsFibreMixing π hπ := isFibreMixing_iff_forall_isTransitiveNonhomogSFT.mpr htrans
  let μy := fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix
  refine ⟨fun y ↦ ⟨μy y, isFibreEquilibriumState_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ
      hsurj hmix y, fun μ' hμ' ↦ hμ'.eq_fiberEquilibriumMeasure hp_inv hp_pos hsurj hmix⟩,
    μy, isFibreEquilibriumState_fiberEquilibriumMeasure P p hp_inv hp_pos π hπ hsurj hmix,
    fun f ε hε ↦ tendsto_fiberAveragingOp_uniform P p hp_inv hp_pos π hπ hsurj hmix f ε hε⟩

end FunctionalAndMeasure
end FanPollicottEquilibrium

end Dynamics

end Papers.arxiv_2101_00608
