/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Zachary Hamaker,
   "Involutions under Bruhat order and labeled Motzkin paths", arXiv:2106.06021v1,
   https://arxiv.org/abs/2106.06021v1, DOI: https://doi.org/10.1016/j.ejc.2022.103513. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Young.YoungDiagram

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Labeled Motzkin Paths, Generating Functions, and Watson's Rook Placements

This module formalizes Section 2.2 (`Labeled Motzkin path, statistics and bijections`), the
Motzkin example of Figure 2, and Section 4.1 (`Watson's description`) of Coopman–Hamaker,
*Involutions under Bruhat order and labeled Motzkin paths* (`arXiv:2106.06021v1`).

## Main declarations

* `Papers.arxiv_2106_06021.stepHeight`, `Papers.arxiv_2106_06021.MotzkinLabeling`,
  `Papers.arxiv_2106_06021.LabeledMotzkinPath`, `Papers.arxiv_2106_06021.LabeledDyckPath`:
  step heights and labeled Motzkin / Dyck paths reusing `Combinatorics.MotzkinPath` and
  `Combinatorics.DyckPath`.
* `Papers.arxiv_2106_06021.statH`, `Papers.arxiv_2106_06021.polyH`,
  `Papers.arxiv_2106_06021.polyHTilde`, `Papers.arxiv_2106_06021.polyH_eq_prod`,
  `Papers.arxiv_2106_06021.dyck_polyH_eq`: generating functions `H[μ; q]` and `H̃[μ; q]`.
* `Papers.arxiv_2106_06021.downStepPos`, `Papers.arxiv_2106_06021.watson_polyHTilde_eq`,
  `Papers.arxiv_2106_06021.watsonYoungDiagram`, `Papers.arxiv_2106_06021.FullRookPlacement`,
  `Papers.arxiv_2106_06021.labeledDyckPathEquivRookPlacement`: Watson's down-step height
  identity and rook-placement bijection on `YoungDiagram`.
* `Papers.arxiv_2106_06021.fig2_motzkin_witness`,
  `Papers.arxiv_2106_06021.literal_swapped_motzkin_unreachable`: Figure 2 witness and source
  discrepancy proof for `arXiv1.tex:314`.

## Source correspondence

* `arXiv1.tex:314-365` (`\label{eq:stat}`, `\label{eq:H-stat}`), `arXiv1.tex:372-377`,
  `arXiv1.tex:381-405` (`\label{fig:bijection}`), `arXiv1.tex:480-496` (`\label{ss:watson}`,
  `\label{eq:watson}`).

## Formalization notes

* `arXiv1.tex:314` writes `D = (-1, 1)` and `L = (0, 1)` (swapped coordinates); no non-empty path
  from `(0, 0)` with steps `(1, 1), (-1, 1), (0, 1)` can reach `(n, 0)`
  (`literal_swapped_motzkin_unreachable`). We use canonical `(1, 1), (1, 0), (1, -1)` matching
  Figure 2 (`arXiv1.tex:384-396`).
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics

/-! ### Step heights, Motzkin labelings, and generating polynomials -/

/-- Height `h_i(μ)` of the `i`-th step of a Motzkin path `μ`, equal to the maximum of its
starting and ending `y`-coordinates. -/
def stepHeight {n j l : ℕ} (μ : MotzkinPath n j l) (i : Fin n) : ℕ :=
  max (μ.height i.castSucc) (μ.height i.succ)

theorem stepHeight_def {n j l : ℕ} (μ : MotzkinPath n j l) (i : Fin n) :
    stepHeight μ i = max (μ.height i.castSucc) (μ.height i.succ) := by rfl

private lemma height_succ_of_step {n j l : ℕ} (μ : MotzkinPath n j l) (i : Fin n) :
    (μ.step i).nextHeight? (μ.height i.castSucc) = some (μ.height i.succ) :=
  μ.nextHeight?_height_castSucc i

theorem stepHeight_of_up {n j l : ℕ} {μ : MotzkinPath n j l} {i : Fin n}
    (h : μ.step i = .up) :
    stepHeight μ i = μ.height i.castSucc + 1 ∧ μ.height i.succ = μ.height i.castSucc + 1 := by
  have hs := height_succ_of_step μ i
  rw [h, MotzkinStep.nextHeight?_up] at hs
  have hs' : μ.height i.succ = μ.height i.castSucc + 1 := Option.some.inj hs.symm
  refine ⟨?_, hs'⟩
  simp [stepHeight_def, hs']

theorem stepHeight_of_level {n j l : ℕ} {μ : MotzkinPath n j l} {i : Fin n}
    (h : μ.step i = .level) :
    stepHeight μ i = μ.height i.castSucc ∧ μ.height i.succ = μ.height i.castSucc := by
  have hs := height_succ_of_step μ i
  rw [h, MotzkinStep.nextHeight?_level] at hs
  have hs' : μ.height i.succ = μ.height i.castSucc := Option.some.inj hs.symm
  refine ⟨?_, hs'⟩
  simp [stepHeight_def, hs']

theorem stepHeight_of_down {n j l : ℕ} {μ : MotzkinPath n j l} {i : Fin n}
    (h : μ.step i = .down) :
    stepHeight μ i = μ.height i.castSucc ∧ μ.height i.castSucc = μ.height i.succ + 1 := by
  have hs := height_succ_of_step μ i
  rw [h] at hs
  cases h0 : μ.height i.castSucc with
  | zero => simp [h0] at hs
  | succ y =>
    rw [h0, MotzkinStep.nextHeight?_down_succ] at hs
    have hs' : μ.height i.succ = y := Option.some.inj hs.symm
    refine ⟨?_, by omega⟩
    simp [stepHeight_def, h0, hs']

theorem pos_stepHeight_of_up {n j l : ℕ} {μ : MotzkinPath n j l} {i : Fin n}
    (h : μ.step i = .up) : 0 < stepHeight μ i := by
  rw [(stepHeight_of_up h).1]
  exact Nat.succ_pos _

theorem pos_stepHeight_of_down {n j l : ℕ} {μ : MotzkinPath n j l} {i : Fin n}
    (h : μ.step i = .down) : 0 < stepHeight μ i := by
  have ⟨h1, h2⟩ := stepHeight_of_down h
  omega

/-- Valid down-step labeling on a Motzkin path `μ`: each down step `i` receives a label
`k ∈ Fin (h_i(μ))` representing the `1`-based label `k + 1 ∈ [h_i(μ)]`. -/
abbrev MotzkinLabeling {n : ℕ} (μ : MotzkinPath n 0 0) : Type :=
  (i : Fin n) → μ.step i = .down → Fin (stepHeight μ i)

/-- A labeled Motzkin path of length `n`. -/
@[ext]
structure LabeledMotzkinPath (n : ℕ) where
  /-- Underlying Motzkin path from `(0, 0)` to `(n, 0)`. -/
  path : MotzkinPath n 0 0
  /-- Down-step labels encoding `λ_i - 1 ∈ {0, ..., h_i(μ) - 1}`. -/
  label : MotzkinLabeling path
  deriving DecidableEq

/-- The `1`-based integer label `λ_i ∈ {1, ..., h_i(μ)}` at a down step `i`. -/
def LabeledMotzkinPath.oneBasedLabel {n : ℕ} (p : LabeledMotzkinPath n) (i : Fin n)
    (h : p.path.step i = .down) : ℕ :=
  (p.label i h).val + 1

theorem LabeledMotzkinPath.oneBasedLabel_bounds {n : ℕ} (p : LabeledMotzkinPath n) (i : Fin n)
    (h : p.path.step i = .down) :
    1 ≤ p.oneBasedLabel i h ∧ p.oneBasedLabel i h ≤ stepHeight p.path i := by
  unfold LabeledMotzkinPath.oneBasedLabel
  exact ⟨Nat.succ_pos _, (p.label i h).isLt⟩

instance LabeledMotzkinPath.instFintype (n : ℕ) : Fintype (LabeledMotzkinPath n) :=
  Fintype.ofEquiv (Σ μ : MotzkinPath n 0 0, MotzkinLabeling μ)
    { toFun := fun ⟨μ, lam⟩ ↦ ⟨μ, lam⟩
      invFun := fun p ↦ ⟨p.path, p.label⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Step contribution `H_i(μ, λ)`: `λ_i - 1` if `μ_i = D`, else `h_i(μ)`. -/
def statHStep {n : ℕ} (p : LabeledMotzkinPath n) (i : Fin n) : ℕ :=
  if h : p.path.step i = .down then (p.label i h).val else stepHeight p.path i

theorem statHStep_of_down {n : ℕ} (p : LabeledMotzkinPath n) {i : Fin n}
    (h : p.path.step i = .down) : statHStep p i = (p.label i h).val := by
  simp [statHStep, h]

theorem statHStep_of_ne_down {n : ℕ} (p : LabeledMotzkinPath n) {i : Fin n}
    (h : p.path.step i ≠ .down) : statHStep p i = stepHeight p.path i := by
  simp [statHStep, h]

/-- Total statistic `H(μ, λ) = ∑ i, H_i(μ, λ)`. -/
def statH {n : ℕ} (p : LabeledMotzkinPath n) : ℕ :=
  ∑ i : Fin n, statHStep p i

theorem statH_def {n : ℕ} (p : LabeledMotzkinPath n) :
    statH p = ∑ i : Fin n, statHStep p i := by rfl

/-- Generating polynomial `H[μ; q] = ∑_{λ} q^{H(μ, λ)}` (`arXiv1.tex:349`). -/
def polyH {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (q : R) : R :=
  ∑ lam : MotzkinLabeling μ, q ^ statH ⟨μ, lam⟩

theorem polyH_def {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (q : R) :
    polyH μ q = ∑ lam : MotzkinLabeling μ, q ^ statH ⟨μ, lam⟩ := by rfl

/-- Factor `H_i[μ; q]` equal to `[h_i(μ)]_q` on down steps and `q^{h_i(μ)}` otherwise. -/
def polyHStep {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (i : Fin n)
    (q : R) : R :=
  if μ.step i = .down then QAnalogue.qInt q (stepHeight μ i) else q ^ stepHeight μ i

/-- Factor `H̃_i[μ; q]` omitting one factor of `q` on every up step. -/
def polyHTildeStep {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (i : Fin n)
    (q : R) : R :=
  if μ.step i = .down then QAnalogue.qInt q (stepHeight μ i)
  else if μ.step i = .up then q ^ (stepHeight μ i - 1)
  else q ^ stepHeight μ i

theorem polyHTildeStep_def {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0)
    (i : Fin n) (q : R) :
    polyHTildeStep μ i q =
      if μ.step i = .down then QAnalogue.qInt q (stepHeight μ i)
      else if μ.step i = .up then q ^ (stepHeight μ i - 1)
      else q ^ stepHeight μ i := by rfl

/-- Modified generating function `H̃[μ; q] = ∏ i, H̃_i[μ; q]`. -/
def polyHTilde {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (q : R) : R :=
  ∏ i : Fin n, polyHTildeStep μ i q

theorem polyHTilde_def {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (q : R) :
    polyHTilde μ q = ∏ i : Fin n, polyHTildeStep μ i q := by rfl

/-- Product formula (`eq:H-stat`, `arXiv1.tex:356`): `H[μ; q] = ∏ i, H_i[μ; q]`. -/
theorem polyH_eq_prod {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0) (q : R) :
    polyH μ q = ∏ i : Fin n, polyHStep μ i q := by
  classical
  have hexp : ∀ lam : MotzkinLabeling μ,
      q ^ statH ⟨μ, lam⟩ = ∏ i : Fin n, q ^ statHStep ⟨μ, lam⟩ i := by
    intro lam
    simp only [statH_def, Finset.prod_pow_eq_pow_sum]
  rw [polyH_def]
  simp_rw [hexp]
  let F : (i : Fin n) → (μ.step i = .down → Fin (stepHeight μ i)) → R :=
    fun i f ↦ if h : μ.step i = .down then q ^ (f h).val else q ^ stepHeight μ i
  have hF : ∀ lam : MotzkinLabeling μ,
      (∏ i : Fin n, q ^ statHStep ⟨μ, lam⟩ i) = ∏ i : Fin n, F i (lam i) := by
    intro lam
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : μ.step i = .down <;> simp [F, statHStep, h]
  simp_rw [hF]
  rw [← Fintype.prod_sum F]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : μ.step i = .down
  · have heq : (∑ f : (μ.step i = .down → Fin (stepHeight μ i)), F i f) =
        ∑ k : Fin (stepHeight μ i), q ^ k.val := by
      refine Fintype.sum_equiv
        { toFun := fun f ↦ f h
          invFun := fun k _ ↦ k
          left_inv := fun f ↦ funext fun h' ↦ rfl
          right_inv := fun k ↦ rfl } _ _ fun f ↦ by simp [F, h]
    rw [heq, Fin.sum_univ_eq_sum_range]
    simp [polyHStep, h, QAnalogue.qInt_def]
  · have huniq : (∑ f : (μ.step i = .down → Fin (stepHeight μ i)), F i f) =
        q ^ stepHeight μ i := by
      have : Unique (μ.step i = .down → Fin (stepHeight μ i)) :=
        ⟨⟨fun hd ↦ absurd hd h⟩, fun f ↦ funext fun hd ↦ absurd hd h⟩
      simp [F, h]
    rw [huniq]
    simp [polyHStep, h]

theorem polyH_eval_one {n : ℕ} (μ : MotzkinPath n 0 0) :
    polyH μ (1 : ℕ) = Fintype.card (MotzkinLabeling μ) := by
  simp [polyH_def]

theorem polyHStep_eq_mul_polyHTildeStep {n : ℕ} {R : Type*} [CommSemiring R]
    (μ : MotzkinPath n 0 0) (i : Fin n) (q : R) :
    polyHStep μ i q = (if μ.step i = .up then q else 1) * polyHTildeStep μ i q := by
  by_cases hd : μ.step i = .down
  · simp [polyHStep, polyHTildeStep, hd]
  · by_cases hu : μ.step i = .up
    · have hpos : 0 < stepHeight μ i := pos_stepHeight_of_up hu
      have hpow : q ^ stepHeight μ i = q * q ^ (stepHeight μ i - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      simp [polyHStep, polyHTildeStep, hu, hpow]
    · simp [polyHStep, polyHTildeStep, hd, hu]

/-! ### Labeled Dyck paths and step counts -/

/-- A labeled Dyck path of length `2 * n` (`\cD^L_{2n}`). -/
@[ext]
structure LabeledDyckPath (n : ℕ) where
  /-- Underlying Dyck path of length `2 * n`. -/
  path : DyckPath (2 * n) 0 0
  /-- Down-step labels `λ_i - 1 ∈ Fin (h_i(δ))`. -/
  label : MotzkinLabeling path.1
  deriving DecidableEq

instance LabeledDyckPath.instFintype (n : ℕ) : Fintype (LabeledDyckPath n) :=
  Fintype.ofEquiv (Σ δ : DyckPath (2 * n) 0 0, MotzkinLabeling δ.1)
    { toFun := fun ⟨δ, lam⟩ ↦ ⟨δ, lam⟩
      invFun := fun p ↦ ⟨p.path, p.label⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Embedding `LabeledDyckPath n` as the Dyck-path subtype of `LabeledMotzkinPath (2 * n)`. -/
def labeledDyckEquivSubtype (n : ℕ) :
    LabeledDyckPath n ≃ { p : LabeledMotzkinPath (2 * n) // p.path.IsDyck } where
  toFun p := ⟨⟨p.path.1, p.label⟩, p.path.2⟩
  invFun p := ⟨⟨p.1.path, p.2⟩, p.1.label⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_filter_lt_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < k).card = k.val := by
  rw [← Finset.card_range k.val]
  refine Finset.card_bij (fun (j : Fin n) _ ↦ j.val) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro m hm
    refine ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩

private lemma card_filter_fin_succ {m : ℕ} (p : Fin (m + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (Finset.univ.filter (fun i : Fin m ↦ p i.succ)).card := by
  rw [Fin.univ_succ, Finset.filter_cons]
  split_ifs with hp
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]
    congr 2
  · rw [Finset.filter_map, Finset.card_map, zero_add]
    congr 1

private lemma card_step_cons {m j k l : ℕ} (s : MotzkinStep)
    (hs : MotzkinStep.nextHeight? j s = some k) (tail : MotzkinPath m k l) (c : MotzkinStep) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ (MotzkinPath.cons s hs tail).step i = c).card =
      (if s = c then 1 else 0) + (Finset.univ.filter fun i : Fin m ↦ tail.step i = c).card := by
  rw [card_filter_fin_succ, MotzkinPath.step_cons_zero]
  congr 1

private theorem up_sub_down_eq_height_of_dyck {m j l : ℕ} (ω : MotzkinPath m j l)
    (hω : ω.IsDyck) :
    (j : ℤ) + ((Finset.univ.filter fun t : Fin m ↦ ω.step t = .up).card : ℤ) -
      ((Finset.univ.filter fun t : Fin m ↦ ω.step t = .down).card : ℤ) = l := by
  induction ω with
  | nil j => simp
  | @cons m j k l s hs tail ih =>
    have htail : tail.IsDyck := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.2
    have hne : s ≠ .level := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.1
    have ih' := ih htail
    rw [card_step_cons s hs tail .up, card_step_cons s hs tail .down]
    cases s with
    | up =>
      simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hs
      subst hs
      simp only [↓reduceIte, reduceCtorEq]
      push_cast
      omega
    | level => exact absurd rfl hne
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
        subst hs
        simp only [reduceCtorEq, ↓reduceIte]
        push_cast
        omega

theorem card_up_down_of_dyck {n : ℕ} (δ : DyckPath (2 * n) 0 0) :
    (Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up).card = n ∧
    (Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down).card = n := by
  let U := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up
  let D := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro t htU htD
    rw [Finset.mem_filter] at htU htD
    rw [htU.2] at htD
    exact absurd htD.2 (by decide)
  have hunion : U ∪ D = Finset.univ := by
    ext t
    simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : δ.1.step t ≠ .level := (MotzkinPath.isDyck_iff δ.1).mp δ.2 t
    cases h : δ.1.step t <;> simp_all
  have hsum : U.card + D.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdiff := up_sub_down_eq_height_of_dyck δ.1 δ.2
  have hZ : (U.card : ℤ) - (D.card : ℤ) = 0 := by
    simpa [U, D] using hdiff
  change U.card = n ∧ D.card = n
  omega

/-- On a Dyck path `δ` of length `2 * n`, `H[δ; q] = q ^ n * H̃[δ; q]` (`arXiv1.tex:377`). -/
theorem dyck_polyH_eq {n : ℕ} {R : Type*} [CommSemiring R] (δ : DyckPath (2 * n) 0 0)
    (q : R) : polyH δ.1 q = q ^ n * polyHTilde δ.1 q := by
  rw [polyH_eq_prod, polyHTilde_def]
  simp_rw [polyHStep_eq_mul_polyHTildeStep]
  rw [Finset.prod_mul_distrib]
  have hup : (∏ i : Fin (2 * n), (if δ.1.step i = .up then q else 1)) = q ^ n := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      (card_up_down_of_dyck δ).1]
  rw [hup]

/-! ### Section 4.1: Watson's down-step heights and Young-diagram rook placements -/

/-- The `(r : Fin n)`-th (`0`-indexed) down-step position of a Dyck path `δ` of length `2 * n`.
In 1-based paper indexing, `d_{r+1}(δ) = (downStepPos δ r).val + 1`. -/
def downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) : Fin n ↪o Fin (2 * n) :=
  (Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down).orderEmbOfFin
    (card_up_down_of_dyck δ).2

theorem step_downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    δ.1.step (downStepPos δ r) = .down := by
  have hmem : downStepPos δ r ∈ Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down :=
    Finset.orderEmbOfFin_mem _ _ r
  exact (Finset.mem_filter.mp hmem).2

private lemma card_prefix_step_cons {m j k l : ℕ} (s : MotzkinStep)
    (hs : MotzkinStep.nextHeight? j s = some k) (tail : MotzkinPath m k l)
    (t : Fin (m + 1)) (c : MotzkinStep) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦
        i.val < t.succ.val ∧ (MotzkinPath.cons s hs tail).step i = c).card =
      (if s = c then 1 else 0) +
        (Finset.univ.filter fun i : Fin m ↦ i.val < t.val ∧ tail.step i = c).card := by
  rw [card_filter_fin_succ]
  have h0 : ((0 : Fin (m + 1)).val < t.succ.val ∧ (MotzkinPath.cons s hs tail).step 0 = c) ↔
      s = c := by
    simp [Fin.val_succ, MotzkinPath.step_cons_zero]
  rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  congr 1

private lemma height_eq_up_sub_down_prefix {m j l : ℕ} (ω : MotzkinPath m j l) (hω : ω.IsDyck)
    (t : Fin (m + 1)) :
    (ω.height t : ℤ) = (j : ℤ) +
      ((Finset.univ.filter fun s : Fin m ↦ s.val < t.val ∧ ω.step s = .up).card : ℤ) -
      ((Finset.univ.filter fun s : Fin m ↦ s.val < t.val ∧ ω.step s = .down).card : ℤ) := by
  induction ω with
  | nil j =>
    fin_cases t
    simp
  | @cons m j k l step0 hs tail ih =>
    have htail : tail.IsDyck := (MotzkinPath.isDyck_cons step0 hs tail).mp hω |>.2
    have hne : step0 ≠ .level := (MotzkinPath.isDyck_cons step0 hs tail).mp hω |>.1
    refine Fin.cases ?_ (fun t' ↦ ?_) t
    · simp
    · have ih' := ih htail t'
      rw [MotzkinPath.height_cons_succ, ih',
        card_prefix_step_cons step0 hs tail t' .up,
        card_prefix_step_cons step0 hs tail t' .down]
      cases step0 with
      | up =>
        simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hs
        subst hs; simp only [↓reduceIte, reduceCtorEq]; push_cast; omega
      | level => exact absurd rfl hne
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' =>
          simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
          subst hs; simp only [reduceCtorEq, ↓reduceIte]; push_cast; omega

/-- Every down step in a Dyck path `δ : DyckPath (2 * n) 0 0` is in the range of `downStepPos δ`. -/
theorem exists_downStepPos_eq {n : ℕ} (δ : DyckPath (2 * n) 0 0)
    {s : Fin (2 * n)} (hs : δ.1.step s = .down) : ∃ i : Fin n, downStepPos δ i = s := by
  let D := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down
  have hsD : s ∈ (D : Set (Fin (2 * n))) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  have hrange : Set.range (downStepPos δ) = (D : Set (Fin (2 * n))) :=
    Finset.range_orderEmbOfFin D (card_up_down_of_dyck δ).2
  rw [← hrange] at hsD
  exact hsD

private lemma card_filter_lt_downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    ((Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down).filter
      (· < downStepPos δ r)).card = r.val := by
  let D := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down
  have h : D.filter (· < downStepPos δ r) =
      (Finset.univ.filter (· < r)).image (downStepPos δ) := by
    ext x
    simp only [D, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxD, hxr⟩
      obtain ⟨k, rfl⟩ := exists_downStepPos_eq δ hxD
      exact ⟨k, (downStepPos δ).lt_iff_lt.mp hxr, rfl⟩
    · rintro ⟨k, hkr, rfl⟩
      exact ⟨step_downStepPos δ k, (downStepPos δ).lt_iff_lt.mpr hkr⟩
  change (D.filter (· < downStepPos δ r)).card = r.val
  rw [h, Finset.card_image_of_injective _ (downStepPos δ).injective, card_filter_lt_fin r]

private lemma card_down_lt_downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    (Finset.univ.filter fun s : Fin (2 * n) ↦
      s.val < (downStepPos δ r).val ∧ δ.1.step s = .down).card = r.val := by
  have heq : (Finset.univ.filter fun s : Fin (2 * n) ↦
      s.val < (downStepPos δ r).val ∧ δ.1.step s = .down) =
      (Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down).filter
        (· < downStepPos δ r) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    exact and_comm
  rw [heq, card_filter_lt_downStepPos]

private lemma card_up_lt_downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    (Finset.univ.filter fun s : Fin (2 * n) ↦
      s.val < (downStepPos δ r).val ∧ δ.1.step s = .up).card =
      (downStepPos δ r).val - r.val ∧ r.val ≤ (downStepPos δ r).val := by
  let S := Finset.univ.filter fun s : Fin (2 * n) ↦ s.val < (downStepPos δ r).val
  let U := Finset.univ.filter fun s : Fin (2 * n) ↦ s.val < (downStepPos δ r).val ∧ δ.1.step s = .up
  let D := Finset.univ.filter fun s : Fin (2 * n) ↦
    s.val < (downStepPos δ r).val ∧ δ.1.step s = .down
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro s hU hD
    rw [Finset.mem_filter] at hU hD
    rw [hU.2.2] at hD
    exact absurd hD.2.2 (by decide)
  have hunion : U ∪ D = S := by
    ext s
    simp only [U, D, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : δ.1.step s ≠ .level := (MotzkinPath.isDyck_iff δ.1).mp δ.2 s
    cases h : δ.1.step s <;> simp_all
  have hScard : S.card = (downStepPos δ r).val := by
    have hS : S = Finset.univ.filter (· < downStepPos δ r) := by
      ext s; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    rw [hS, card_filter_lt_fin]
  have hDcard : D.card = r.val := card_down_lt_downStepPos δ r
  have hsum : U.card + D.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hScard, hDcard] at hsum
  change U.card = (downStepPos δ r).val - r.val ∧ r.val ≤ (downStepPos δ r).val
  omega

/-- Down-step height formula (`arXiv1.tex:486-487`): for the `(r+1)`-th down step at position
`d_{r+1}(δ) = (downStepPos δ r).val + 1`, `h_{d_{r+1}(δ)}(δ) = d_{r+1}(δ) - 2(r+1) + 1`. -/
theorem stepHeight_downStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    stepHeight δ.1 (downStepPos δ r) = (downStepPos δ r).val - 2 * r.val ∧
      2 * r.val < (downStepPos δ r).val := by
  have hd := step_downStepPos δ r
  have h1 := (stepHeight_of_down hd).1
  have hpref := height_eq_up_sub_down_prefix δ.1 δ.2 (downStepPos δ r).castSucc
  have hU := card_up_lt_downStepPos δ r
  have hD := card_down_lt_downStepPos δ r
  have hpos := pos_stepHeight_of_down hd
  simp only [Fin.val_castSucc] at hpref
  rw [hU.1, hD] at hpref
  have hle1 : r.val ≤ (downStepPos δ r).val := hU.2
  have hle2 : 2 * r.val < (downStepPos δ r).val := by omega
  refine ⟨?_, hle2⟩
  omega

private lemma sum_filter_fin_succ {m : ℕ} (p : Fin (m + 1) → Prop) [DecidablePred p]
    (f : Fin (m + 1) → ℤ) :
    ∑ i ∈ Finset.univ.filter p, f i =
      (if p 0 then f 0 else 0) + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ p i.succ), f i.succ := by
  rw [Fin.univ_succ, Finset.filter_cons]
  split_ifs with hp
  · rw [Finset.sum_cons, Finset.filter_map, Finset.sum_map]
    congr 1
  · rw [Finset.filter_map, Finset.sum_map, zero_add]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl

private lemma sum_up_sub_one_eq_sum_down_sub_one {n : ℕ} (δ : DyckPath (2 * n) 0 0) :
    ∑ i ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ δ.1.step t = .up),
      (stepHeight δ.1 i - 1) =
    ∑ i ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ δ.1.step t = .down),
      (stepHeight δ.1 i - 1) := by
  have hsum_step : ∀ k : ℕ,
      (∑ i ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ δ.1.step t = .up),
        if stepHeight δ.1 i - 1 = k then (1 : ℕ) else 0) =
      (∑ i ∈ Finset.univ.filter (fun t : Fin (2 * n) ↦ δ.1.step t = .down),
        if stepHeight δ.1 i - 1 = k then (1 : ℕ) else 0) := by
    intro k
    have hZ : ∀ m j l (ω : MotzkinPath m j l), ω.IsDyck →
        ((∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ ω.step t = .up),
            if stepHeight ω i - 1 = k then (1 : ℤ) else 0) -
          (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ ω.step t = .down),
            if stepHeight ω i - 1 = k then (1 : ℤ) else 0)) =
        (if j ≤ k then 1 else 0) - (if l ≤ k then 1 else 0) := by
      intro m j l ω hω
      induction ω with
      | nil j => simp
      | @cons m j k' l s hs tail ih =>
        have htail := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.2
        have hne := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.1
        have ih' := ih htail
        have hstepH : ∀ t : Fin m, stepHeight (MotzkinPath.cons s hs tail) t.succ =
            stepHeight tail t := fun t ↦ by
          simp [stepHeight_def, Fin.castSucc_succ]
        have hup := sum_filter_fin_succ
          (fun t : Fin (m + 1) ↦ (MotzkinPath.cons s hs tail).step t = .up)
          (fun i ↦ if stepHeight (MotzkinPath.cons s hs tail) i - 1 = k then (1 : ℤ) else 0)
        have hdown := sum_filter_fin_succ
          (fun t : Fin (m + 1) ↦ (MotzkinPath.cons s hs tail).step t = .down)
          (fun i ↦ if stepHeight (MotzkinPath.cons s hs tail) i - 1 = k then (1 : ℤ) else 0)
        have hup_eq : (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦
            (MotzkinPath.cons s hs tail).step t.succ = .up),
            if stepHeight (MotzkinPath.cons s hs tail) i.succ - 1 = k then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ tail.step t = .up),
              if stepHeight tail i - 1 = k then (1 : ℤ) else 0 := by
          refine Finset.sum_congr ?_ fun t _ ↦ by rw [hstepH]
          ext t
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, MotzkinPath.step_cons_succ]
        have hdown_eq : (∑ i ∈ Finset.univ.filter (fun t : Fin m ↦
            (MotzkinPath.cons s hs tail).step t.succ = .down),
            if stepHeight (MotzkinPath.cons s hs tail) i.succ - 1 = k then (1 : ℤ) else 0) =
            ∑ i ∈ Finset.univ.filter (fun t : Fin m ↦ tail.step t = .down),
              if stepHeight tail i - 1 = k then (1 : ℤ) else 0 := by
          refine Finset.sum_congr ?_ fun t _ ↦ by rw [hstepH]
          ext t
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, MotzkinPath.step_cons_succ]
        simp only [MotzkinPath.step_cons_zero] at hup hdown
        rw [hup, hdown, hup_eq, hdown_eq]
        cases s with
        | up =>
          have h0 : stepHeight (MotzkinPath.cons .up hs tail) 0 = j + 1 := by
            have h := (stepHeight_of_up (μ := MotzkinPath.cons .up hs tail) (i := 0) rfl).1
            rw [Fin.castSucc_zero, MotzkinPath.height_cons_zero] at h
            exact h
          rw [h0]
          simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hs
          subst hs
          simp only [↓reduceIte, reduceCtorEq, Nat.add_sub_cancel]
          omega
        | level => exact absurd rfl hne
        | down =>
          have h0 : stepHeight (MotzkinPath.cons .down hs tail) 0 = j := by
            have h := (stepHeight_of_down (μ := MotzkinPath.cons .down hs tail) (i := 0) rfl).1
            rw [Fin.castSucc_zero, MotzkinPath.height_cons_zero] at h
            exact h
          rw [h0]
          cases j with
          | zero => simp at hs
          | succ j' =>
            simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
            subst hs
            simp only [reduceCtorEq, ↓reduceIte, Nat.add_sub_cancel]
            omega
    have hZ0 := hZ (2 * n) 0 0 δ.1 δ.2
    simp only [sub_self] at hZ0
    have hZeq := sub_eq_zero.mp hZ0
    exact_mod_cast hZeq
  have hexp : ∀ (S : Finset (Fin (2 * n))),
      ∑ i ∈ S, (stepHeight δ.1 i - 1) =
      ∑ k ∈ Finset.range (2 * n + 1), k * ∑ i ∈ S, if stepHeight δ.1 i - 1 = k then 1 else 0 := by
    intro S
    symm
    simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle : stepHeight δ.1 i - 1 < 2 * n + 1 := by
      have hh : ∀ m j l (ω : MotzkinPath m j l) (t : Fin (m + 1)), ω.height t ≤ j + m := by
        intro m j l ω t
        induction ω with
        | nil j => simp
        | @cons m j k' l s hs tail ih =>
          refine Fin.cases (by simp) (fun t' ↦ ?_) t
          rw [MotzkinPath.height_cons_succ]
          have h1 := ih t'
          cases s with
          | up =>
            simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hs
            omega
          | level =>
            simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hs
            omega
          | down =>
            cases j with
            | zero => simp at hs
            | succ j' =>
              simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
              omega
      have ha := hh (2 * n) 0 0 δ.1 i.castSucc
      have hb := hh (2 * n) 0 0 δ.1 i.succ
      rw [stepHeight_def]
      omega
    rw [Finset.sum_ite_eq]
    simp [hle]
  rw [hexp, hexp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsum_step k]

/-- Watson's down-step weight identity (`arXiv1.tex:482, 487`):
`H̃[δ; q] = ∏ r : Fin n, q ^ (d_{r+1} - 2(r+1)) * [d_{r+1} - 2(r+1) + 1]_q`. -/
theorem watson_polyHTilde_eq {n : ℕ} {R : Type*} [CommSemiring R] (δ : DyckPath (2 * n) 0 0)
    (q : R) :
    polyHTilde δ.1 q =
      ∏ r : Fin n, q ^ ((downStepPos δ r).val + 1 - 2 * (r.val + 1)) *
        QAnalogue.qInt q ((downStepPos δ r).val + 1 - 2 * (r.val + 1) + 1) := by
  let U := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up
  let D := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .down
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro t htU htD
    rw [Finset.mem_filter] at htU htD
    rw [htU.2] at htD
    exact absurd htD.2 (by decide)
  have hunion : U ∪ D = Finset.univ := by
    ext t
    simp only [U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne := (MotzkinPath.isDyck_iff δ.1).mp δ.2 t
    cases h : δ.1.step t <;> simp_all
  rw [polyHTilde_def, ← hunion, Finset.prod_union hdisj]
  have hU : ∏ i ∈ U, polyHTildeStep δ.1 i q = q ^ ∑ i ∈ U, (stepHeight δ.1 i - 1) := by
    have hterm : ∀ i ∈ U, polyHTildeStep δ.1 i q = q ^ (stepHeight δ.1 i - 1) := by
      intro i hi
      have hsu := (Finset.mem_filter.mp hi).2
      simp [polyHTildeStep, hsu]
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
  have hD : ∏ i ∈ D, polyHTildeStep δ.1 i q = ∏ i ∈ D, QAnalogue.qInt q (stepHeight δ.1 i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hsd := (Finset.mem_filter.mp hi).2
    simp [polyHTildeStep, hsd]
  rw [hU, hD, sum_up_sub_one_eq_sum_down_sub_one δ, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun i _ ↦ ⟨(D.filter (· < i)).card, ?_⟩) ?_ ?_ ?_ ?_
  · have hsub : D.filter (· < i) ⊂ D := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨i, ‹_›, fun h ↦ (Finset.mem_filter.mp h).2.false⟩
    calc (D.filter (· < i)).card < D.card := Finset.card_lt_card hsub
      _ = n := (card_up_down_of_dyck δ).2
  · intro _ _; exact Finset.mem_univ _
  · intro a₁ ha₁ a₂ ha₂ h
    have hval : (D.filter (· < a₁)).card = (D.filter (· < a₂)).card := Fin.mk.inj h
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exfalso
      have hss : D.filter (· < a₁) ⊂ D.filter (· < a₂) :=
        (Finset.ssubset_iff_of_subset (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩)).mpr
          ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, hlt⟩, fun h' ↦ (Finset.mem_filter.mp h').2.false⟩
      exact (Finset.card_lt_card hss).ne hval
    · rfl
    · exfalso
      have hss : D.filter (· < a₂) ⊂ D.filter (· < a₁) :=
        (Finset.ssubset_iff_of_subset (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hgt⟩)).mpr
          ⟨a₂, Finset.mem_filter.mpr ⟨ha₂, hgt⟩, fun h' ↦ (Finset.mem_filter.mp h').2.false⟩
      exact (Finset.card_lt_card hss).ne hval.symm
  · intro r _
    refine ⟨downStepPos δ r, Finset.orderEmbOfFin_mem _ _ r, ?_⟩
    ext
    dsimp only
    exact card_filter_lt_downStepPos δ r
  · intro i hi
    have hsd : δ.1.step i = .down := (Finset.mem_filter.mp hi).2
    obtain ⟨r, rfl⟩ := exists_downStepPos_eq δ hsd
    have hidx : (D.filter (· < downStepPos δ r)).card = r.val := card_filter_lt_downStepPos δ r
    have hs := stepHeight_downStepPos δ r
    have he1 : stepHeight δ.1 (downStepPos δ r) - 1 =
        (downStepPos δ r).val + 1 - 2 * (r.val + 1) := by omega
    have he2 : stepHeight δ.1 (downStepPos δ r) =
        (downStepPos δ r).val + 1 - 2 * (r.val + 1) + 1 := by omega
    simp_rw [hidx, he1, he2]

/-! ### Figure 2 example and source erratum on step-coordinate convention -/

/-- Underlying Motzkin path of Figure 2 (`arXiv1.tex:381-405`). -/
def fig2Path : MotzkinPath 11 0 0 :=
  .cons .up rfl (.cons .up rfl (.cons .level rfl (.cons .down rfl
  (.cons .up rfl (.cons .up rfl (.cons .level rfl (.cons .level rfl
  (.cons .down rfl (.cons .down rfl (.cons .down rfl (.nil 0)))))))))))

/-- Down-step labeling of Figure 2 (`arXiv1.tex:381-405`). -/
def fig2Label : MotzkinLabeling fig2Path := fun i h ↦
  if hi3 : i = ⟨3, by decide⟩ then ⟨1, by rw [hi3]; decide⟩
  else if hi8 : i = ⟨8, by decide⟩ then ⟨1, by rw [hi8]; decide⟩
  else ⟨0, pos_stepHeight_of_down h⟩

private lemma fig2_statH_eq : statH ⟨fig2Path, fig2Label⟩ = 18 := by
  rw [statH_def, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  rfl

private def fig2Steps : Fin 11 → MotzkinStep :=
  ![MotzkinStep.up, .up, .level, .down, .up, .up, .level, .level, .down, .down, .down]

private def fig2Heights : Fin 11 → ℕ :=
  ![1, 2, 2, 2, 2, 3, 3, 3, 3, 2, 1]

private lemma fig2_step_val (i : Fin 11) :
    (fig2Path.step i, stepHeight fig2Path i) = (fig2Steps i, fig2Heights i) := by
  fin_cases i <;> rfl

/-- Concrete witness for Figure 2 (`arXiv1.tex:361-365, 381-405`): `H(μ, λ) = 18`,
`H[μ; q] = q ^ 16 * (1 + q) ^ 2 * (1 + q + q ^ 2)`, and
`H̃[μ; q] = q ^ 12 * (1 + q) ^ 2 * (1 + q + q ^ 2)`. -/
theorem fig2_motzkin_witness {R : Type*} [CommSemiring R] (q : R) :
    statH ⟨fig2Path, fig2Label⟩ = 18 ∧
    polyH fig2Path q = q ^ 16 * (1 + q) ^ 2 * (1 + q + q ^ 2) ∧
    polyHTilde fig2Path q = q ^ 12 * (1 + q) ^ 2 * (1 + q + q ^ 2) := by
  refine ⟨fig2_statH_eq, ?_, ?_⟩
  · have hcongr : ∀ i : Fin 11, polyHStep fig2Path i q =
        (if fig2Steps i = .down then QAnalogue.qInt q (fig2Heights i)
          else q ^ fig2Heights i) := by
      intro i
      have h1 : fig2Path.step i = fig2Steps i := congrArg Prod.fst (fig2_step_val i)
      have h2 : stepHeight fig2Path i = fig2Heights i := congrArg Prod.snd (fig2_step_val i)
      simp only [polyHStep, h1, h2]
    rw [polyH_eq_prod, Finset.prod_congr rfl (fun i _ ↦ hcongr i)]
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      fig2Steps, fig2Heights, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    ring
  · have hcongr : ∀ i : Fin 11, polyHTildeStep fig2Path i q =
        (if fig2Steps i = .down then QAnalogue.qInt q (fig2Heights i)
          else if fig2Steps i = .up then q ^ (fig2Heights i - 1)
          else q ^ fig2Heights i) := by
      intro i
      have h1 : fig2Path.step i = fig2Steps i := congrArg Prod.fst (fig2_step_val i)
      have h2 : stepHeight fig2Path i = fig2Heights i := congrArg Prod.snd (fig2_step_val i)
      simp only [polyHTildeStep, h1, h2]
    rw [polyHTilde_def, Finset.prod_congr rfl (fun i _ ↦ hcongr i)]
    simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      fig2Steps, fig2Heights, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp [QAnalogue.qInt_def, Finset.sum_range_succ]
    ring

/-- Source discrepancy witness (`arXiv1.tex:314`): if Motzkin steps are literally taken
as `U = (1, 1)`, `D = (-1, 1)`, and `L = (0, 1)`, every non-empty step sequence from `(0, 0)` has
final `y`-coordinate equal to `n > 0` and therefore cannot reach `(n, 0)`. -/
theorem literal_swapped_motzkin_unreachable {n : ℕ} (hn : 0 < n)
    (steps : Fin n → ℤ × ℤ)
    (hsteps : ∀ i : Fin n, steps i = (1, 1) ∨ steps i = (-1, 1) ∨ steps i = (0, 1)) :
    (∑ i : Fin n, (steps i).2) ≠ 0 := by
  have hy : ∀ i : Fin n, (steps i).2 = 1 := by
    intro i
    rcases hsteps i with h | h | h <;> simp [h]
  simp [hy, hn.ne']

end Papers.arxiv_2106_06021
