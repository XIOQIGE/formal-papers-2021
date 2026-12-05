module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Ovenhouse, "$q$-Rationals and
   Finite Schubert Varieties", arXiv:2111.07912, https://arxiv.org/abs/2111.07912, DOI:
   https://doi.org/10.5802/crmath.446. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.UpperLower.CompleteLattice
public import Papers.arxiv_2111_07912.GaussianGenerating
public import Papers.arxiv_2111_07912.QRational

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fence Posets, Order-Ideal Lattices, and Dual Words

This module formalizes Subsection 2.1 (`qrats.tex` lines 364–478) and the step-word combinatorics
of Subsection 2.2 (`qrats.tex` lines 526–549) of Nicholas Ovenhouse, *"$q$-Rationals and Finite
Schubert Varieties"* (`arXiv:2111.07912`, `qrats.tex`), establishing
fence posets $F(r/s)$, distributive order-ideal lattices $L(r/s)$, and Theorem 2.1.1 under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2111_07912.dualWord`, `Papers.arxiv_2111_07912.EvenCF.snakeWord`,
  `Papers.arxiv_2111_07912.count_R_snakeWord`, `Papers.arxiv_2111_07912.count_U_snakeWord`,
  `Papers.arxiv_2111_07912.length_snakeWord`: dual step words and continued-fraction snake words.
- `Papers.arxiv_2111_07912.FenceElem`, `Papers.arxiv_2111_07912.FencePoset`,
  `Papers.arxiv_2111_07912.RatFencePoset`, `Papers.arxiv_2111_07912.FenceLattice`,
  `Papers.arxiv_2111_07912.RatFenceLattice`,
  `Papers.arxiv_2111_07912.numPoly_eq_sum_fenceLattice`,
  `Papers.arxiv_2111_07912.qRationalNum_eq_sum_ratFenceLattice`,
  `Papers.arxiv_2111_07912.card_fenceLattice_eq_num`: fence posets $F(r/s)$, distributive
  order-ideal lattices $L(r/s)$, and their rank-generating polynomial $\mathcal{R}(q)$.

## Source correspondence

- `qrats.tex`, Subsection 2.1 (`\label{sec:q_rational_wt_gen}`,
  lines 364–478):
  - Definition 2.1.1 (lines 374–385): `FenceElem`, `FencePoset`, `RatFencePoset`, `FenceLattice`,
    `RatFenceLattice`.
  - Theorem 2.1.1 (lines 389–391): `numPoly_eq_sum_fenceLattice`,
    `qRationalNum_eq_sum_ratFenceLattice`, `coeff_qRationalNum_eq_card_ratFenceLattice_rank`,
    `card_fenceLattice_eq_num`, `card_ratFenceLattice_eq_num`.
  - `\label{ex:seven_thirds}` and `\label{fig:seven_thirds}` (Example 2.1.1, Figure 2, lines
    404–477): `card_ratFencePoset_seven_thirds`, `card_ratFenceLattice_seven_thirds`.
- `qrats.tex`, Subsection 2.2 (lines 526–549):
  - Definition 2.2.1 (lines 526–531): `dualWord`, `dualWord_dualWord`.
  - Definition 2.2.2 (lines 545–549): `EvenCF.snakeWord`, `count_R_snakeWord`, `count_U_snakeWord`,
    `length_snakeWord`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_07912

open scoped Matrix Polynomial

private theorem beq_R_R : (Step.R == Step.R) = true := rfl
private theorem beq_U_U : (Step.U == Step.U) = true := rfl
private theorem beq_R_U : (Step.R == Step.U) = false := rfl
private theorem beq_U_R : (Step.U == Step.R) = false := rfl
attribute [local simp] beq_R_R beq_U_U beq_R_U beq_U_R

/-! ### Part 1: Dual words and continued-fraction snake words -/

/-- The dual word $w^*$ of a step word $w \in \{R, U\}^*$, obtained by toggling odd-indexed
(1-based; even 0-based) positions via `Step.dual`. -/
def dualWord : List Step → List Step
  | [] => []
  | [s] => [s.dual]
  | s₁ :: s₂ :: rest => s₁.dual :: s₂ :: dualWord rest

/-- Structural unfolding of `dualWord`. -/
theorem dualWord_def (w : List Step) :
    dualWord w = match w with
      | [] => []
      | [s] => [s.dual]
      | s₁ :: s₂ :: rest => s₁.dual :: s₂ :: dualWord rest := by
  cases w with | nil => rfl | cons _ tl => cases tl <;> rfl

@[simp] theorem dualWord_nil : dualWord [] = [] := by rfl
@[simp] theorem dualWord_singleton (s : Step) : dualWord [s] = [s.dual] := by rfl
@[simp] theorem dualWord_cons_cons (s₁ s₂ : Step) (rest : List Step) :
    dualWord (s₁ :: s₂ :: rest) = s₁.dual :: s₂ :: dualWord rest := by rfl

/-- Taking the dual word preserves length. -/
@[simp] theorem length_dualWord : ∀ w : List Step, (dualWord w).length = w.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [length_dualWord rest]

/-- Word duality is an involution: $(w^*)^* = w$. -/
@[simp] theorem dualWord_dualWord : ∀ w : List Step, dualWord (dualWord w) = w
  | [] => rfl
  | [_] => by simp
  | _ :: _ :: rest => by simp [dualWord_dualWord rest]

private def tailSnakeWord : List (ℕ × ℕ) → List Step
  | [] => []
  | [(a, b)] => List.replicate a Step.R ++ List.replicate (b - 1) Step.U
  | (a, b) :: p :: rest =>
      List.replicate a Step.R ++ List.replicate b Step.U ++ tailSnakeWord (p :: rest)

private def snakeWordAux : List (ℕ × ℕ) → List Step
  | [] => []
  | [(a, b)] => List.replicate (a - 1) Step.R ++ List.replicate (b - 1) Step.U
  | (a, b) :: p :: rest =>
      List.replicate (a - 1) Step.R ++ List.replicate b Step.U ++ tailSnakeWord (p :: rest)

private lemma tailSnakeWord_eq_cons_snakeWordAux {l : List (ℕ × ℕ)} (hne : l ≠ [])
    (hfst : ∀ p ∈ l, 0 < p.1) : tailSnakeWord l = Step.R :: snakeWordAux l := by
  match l with
  | [] => exact absurd rfl hne
  | [(a, b)] =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hfst (a, b) List.mem_cons_self).ne'
    simp [tailSnakeWord, snakeWordAux, List.replicate_succ]
  | (a, b) :: p :: rest =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hfst (a, b) List.mem_cons_self).ne'
    simp [tailSnakeWord, snakeWordAux, List.replicate_succ]

/-- The step word $R^{a_1 - 1} U^{a_2} R^{a_3} U^{a_4} \cdots R^{a_{2m-1}} U^{a_{2m} - 1}$
associated to an even-length positive continued fraction `cf : EvenCF`. -/
def EvenCF.snakeWord (cf : EvenCF) : List Step := snakeWordAux cf.pairs

@[simp] theorem EvenCF.snakeWord_single (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (EvenCF.single a b ha hb).snakeWord =
      List.replicate (a - 1) Step.R ++ List.replicate (b - 1) Step.U := by
  simp [EvenCF.snakeWord, snakeWordAux]

@[simp] theorem EvenCF.snakeWord_cons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (cf : EvenCF) :
    (EvenCF.cons a b ha hb cf).snakeWord =
      List.replicate (a - 1) Step.R ++ List.replicate b Step.U ++ Step.R :: cf.snakeWord := by
  have htail := tailSnakeWord_eq_cons_snakeWordAux cf.nonempty cf.pos_fst
  rw [EvenCF.snakeWord, EvenCF.cons_pairs]
  rcases h : cf.pairs with _ | ⟨p, rest⟩
  · exact absurd h cf.nonempty
  · rw [h] at htail; simp [EvenCF.snakeWord, h, snakeWordAux, htail]

/-- The number of `Step.R` letters in `cf.snakeWord` is `cf.oddSum - 1`. -/
theorem count_R_snakeWord (cf : EvenCF) : cf.snakeWord.count Step.R = cf.oddSum - 1 := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => simp [List.count_replicate]
  | cons a b ha hb rest ih => have := rest.oddSum_pos; simp [List.count_replicate, ih]; omega

/-- The number of `Step.U` letters in `cf.snakeWord` is `cf.evenSum - 1`. -/
theorem count_U_snakeWord (cf : EvenCF) : cf.snakeWord.count Step.U = cf.evenSum - 1 := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => simp [List.count_replicate]
  | cons a b ha hb rest ih => have := rest.evenSum_pos; simp [List.count_replicate, ih]; omega

/-- The length of `cf.snakeWord` is `cf.totalSum - 2`. -/
@[simp] theorem length_snakeWord (cf : EvenCF) : cf.snakeWord.length = cf.totalSum - 2 := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb => simp; omega
  | cons a b ha hb rest ih => have := rest.two_le_totalSum; simp [ih]; omega

/-! ### Part 2: Fence poset $F(r/s)$, order-ideal lattice $L(r/s)$, and Theorem 2.1.1 -/

/-- Elements $\{x_1, \dots, x_{k+1}\}$ of the fence poset determined by a step word
`w : List Step`, indexed by `0, ..., w.length`. -/
@[ext]
structure FenceElem (w : List Step) where
  /-- Zero-based vertex index in `{0, ..., w.length}`. -/
  val : ℕ
  /-- Bound `val < w.length + 1`. -/
  isLt : val < w.length + 1
  deriving DecidableEq, Repr

/-- Canonical bijection between `FenceElem w` and `Fin (w.length + 1)`. -/
def FenceElem.equivFin (w : List Step) : FenceElem w ≃ Fin (w.length + 1) where
  toFun x := ⟨x.val, x.isLt⟩
  invFun i := ⟨i.val, i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem FenceElem.val_equivFin_apply {w : List Step} (x : FenceElem w) :
    (FenceElem.equivFin w x).val = x.val := by rfl

@[simp] theorem FenceElem.val_equivFin_symm_apply {w : List Step} (i : Fin (w.length + 1)) :
    ((FenceElem.equivFin w).symm i).val = i.val := by rfl

/-- Finite-type structure on `FenceElem w` of cardinality `w.length + 1`. -/
instance instFintypeFenceElem (w : List Step) : Fintype (FenceElem w) :=
  Fintype.ofEquiv (Fin (w.length + 1)) (FenceElem.equivFin w).symm

@[simp] theorem card_fenceElem (w : List Step) : Fintype.card (FenceElem w) = w.length + 1 := by
  rw [Fintype.card_congr (FenceElem.equivFin w), Fintype.card_fin]

/-- Initial vertex `0` of `FenceElem w`. -/
instance instZeroFenceElem (w : List Step) : Zero (FenceElem w) := ⟨⟨0, Nat.zero_lt_succ _⟩⟩

@[simp] theorem FenceElem.val_zero (w : List Step) : (0 : FenceElem w).val = 0 := by rfl

/-- Shifts an element of `FenceElem w` into `FenceElem (s :: w)`. -/
def FenceElem.succ (s : Step) {w : List Step} (x : FenceElem w) : FenceElem (s :: w) :=
  ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩

@[simp] theorem FenceElem.val_succ (s : Step) {w : List Step} (x : FenceElem w) :
    (x.succ s).val = x.val + 1 := by rfl

/-- Partial order on `FenceElem w` generated by the fence cover relations: `k < k + 1` when
`w[k] = Step.R` (upward step) and `k + 1 < k` when `w[k] = Step.U` (downward step). -/
instance instPartialOrderFenceElem (w : List Step) : PartialOrder (FenceElem w) where
  le a b :=
    a = b ∨
      (a.val < b.val ∧ ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → w[k] = Step.R) ∨
      (b.val < a.val ∧ ∀ k : Fin w.length, b.val ≤ k.val → k.val < a.val → w[k] = Step.U)
  le_refl a := Or.inl rfl
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨hlt, hR⟩ | ⟨hgt, hU⟩
    · rfl
    · rcases hba with rfl | ⟨_, _⟩ | ⟨_, hU⟩
      · rfl
      · omega
      · exfalso
        let idx : Fin w.length := ⟨a.val, by have := b.isLt; omega⟩
        have h1 := hR idx (le_refl _) hlt; have h2 := hU idx (le_refl _) hlt
        rw [h1] at h2; exact Step.noConfusion h2
    · rcases hba with rfl | ⟨_, hR⟩ | ⟨_, _⟩
      · rfl
      · exfalso
        let idx : Fin w.length := ⟨b.val, by have := a.isLt; omega⟩
        have h1 := hU idx (le_refl _) hgt; have h2 := hR idx (le_refl _) hgt
        rw [h1] at h2; exact Step.noConfusion h2
      · omega
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨hab_lt, hab_R⟩ | ⟨hba_lt, hab_U⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hbc_lt, hbc_R⟩ | ⟨_, hbc_U⟩
      · exact Or.inr (Or.inl ⟨hab_lt, hab_R⟩)
      · refine Or.inr (Or.inl ⟨hab_lt.trans hbc_lt, fun k hka hkc ↦ ?_⟩)
        exact if hkb : k.val < b.val then hab_R k hka hkb else hbc_R k (not_lt.mp hkb) hkc
      · exfalso
        let idx : Fin w.length := ⟨b.val - 1, by have := b.isLt; omega⟩
        have hR := hab_R idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        have hU := hbc_U idx (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        rw [hR] at hU; exact Step.noConfusion hU
    · rcases hbc with rfl | ⟨hbc_lt, hbc_R⟩ | ⟨hcb_lt, hbc_U⟩
      · exact Or.inr (Or.inr ⟨hba_lt, hab_U⟩)
      · exfalso
        let idx : Fin w.length := ⟨b.val, by have := a.isLt; omega⟩
        have hU := hab_U idx (le_refl _) hba_lt; have hR := hbc_R idx (le_refl _) hbc_lt
        rw [hR] at hU; exact Step.noConfusion hU
      · refine Or.inr (Or.inr ⟨hcb_lt.trans hba_lt, fun k hkc hka ↦ ?_⟩)
        exact if hkb : k.val < b.val then hbc_U k hkc hkb else hab_U k (not_lt.mp hkb) hka

/-- Explicit characterization of the fence partial order on `FenceElem w`. -/
theorem FenceElem.le_iff {w : List Step} {a b : FenceElem w} :
    a ≤ b ↔
      a = b ∨
        (a.val < b.val ∧ ∀ k : Fin w.length, a.val ≤ k.val → k.val < b.val → w[k] = Step.R) ∨
        (b.val < a.val ∧ ∀ k : Fin w.length, b.val ≤ k.val → k.val < a.val → w[k] = Step.U) :=
  Iff.rfl

/-- Decidable order relation on `FenceElem w`. -/
instance instDecidableLEFenceElem (w : List Step) : DecidableLE (FenceElem w) :=
  fun _ _ ↦ decidable_of_iff _ FenceElem.le_iff.symm

/-- Upward fence cover step: if `w[k] = Step.R`, then `x_k < x_{k+1}` in `FenceElem w`. -/
theorem FenceElem.lt_succ_of_eq_R {w : List Step} (k : Fin w.length) (hR : w[k] = Step.R) :
    (⟨k.val, by omega⟩ : FenceElem w) < ⟨k.val + 1, by omega⟩ := by
  rw [lt_iff_le_and_ne, FenceElem.le_iff]
  refine ⟨Or.inr (Or.inl ⟨Nat.lt_succ_self _, fun j h1 h2 ↦ ?_⟩), fun h ↦ ?_⟩
  · dsimp only at h1 h2; rwa [show j = k from Fin.ext (by omega)]
  · exact Nat.ne_of_lt (Nat.lt_succ_self k.val) (congrArg FenceElem.val h)

/-- Downward fence cover step: if `w[k] = Step.U`, then `x_{k+1} < x_k` in `FenceElem w`. -/
theorem FenceElem.succ_lt_of_eq_U {w : List Step} (k : Fin w.length) (hU : w[k] = Step.U) :
    (⟨k.val + 1, by omega⟩ : FenceElem w) < ⟨k.val, by omega⟩ := by
  rw [lt_iff_le_and_ne, FenceElem.le_iff]
  refine ⟨Or.inr (Or.inr ⟨Nat.lt_succ_self _, fun j h1 h2 ↦ ?_⟩), fun h ↦ ?_⟩
  · dsimp only at h1 h2; rwa [show j = k from Fin.ext (by omega)]
  · exact (Nat.ne_of_lt (Nat.lt_succ_self k.val)).symm (congrArg FenceElem.val h)

/-- Adjacent-step characterization of lower sets in `FenceElem w`. -/
theorem isLowerSet_fenceElem_iff {w : List Step} {I : Set (FenceElem w)} :
    IsLowerSet I ↔
      ∀ k : Fin w.length,
        (w[k] = Step.R → ⟨k.val + 1, by omega⟩ ∈ I → ⟨k.val, by omega⟩ ∈ I) ∧
        (w[k] = Step.U → ⟨k.val, by omega⟩ ∈ I → ⟨k.val + 1, by omega⟩ ∈ I) := by
  refine ⟨fun hI k ↦ ⟨fun hR hk1 ↦ hI (FenceElem.lt_succ_of_eq_R k hR).le hk1,
      fun hU hk ↦ hI (FenceElem.succ_lt_of_eq_U k hU).le hk⟩, fun hadj a b hba ha ↦ ?_⟩
  rcases FenceElem.le_iff.mp hba with rfl | ⟨hlt, hR⟩ | ⟨hgt, hU⟩
  · exact ha
  · have hstep : ∀ d : ℕ, b.val + d ≤ a.val →
        (⟨a.val - d, by have := a.isLt; omega⟩ : FenceElem w) ∈ I := by
      intro d hd; induction d with
      | zero => simpa using ha
      | succ d ih =>
        let k : Fin w.length := ⟨a.val - (d + 1), by have := a.isLt; omega⟩
        have hk1 : (⟨k.val + 1, by omega⟩ : FenceElem w) = ⟨a.val - d, by have := a.isLt; omega⟩ :=
          FenceElem.ext (by dsimp [k]; omega)
        exact (hadj k).1 (hR k (by dsimp [k]; omega) (by dsimp [k]; omega)) (hk1 ▸ ih (by omega))
    convert hstep (a.val - b.val) (by omega) using 1; ext; dsimp; omega
  · have hstep : ∀ d : ℕ, ∀ hd : a.val + d ≤ b.val,
        (⟨a.val + d, by have := b.isLt; omega⟩ : FenceElem w) ∈ I := by
      intro d hd; induction d with
      | zero => simpa using ha
      | succ d ih =>
        let k : Fin w.length := ⟨a.val + d, by have := b.isLt; omega⟩
        exact (hadj k).2 (hU k (by dsimp [k]; omega) (by dsimp [k]; omega)) (ih (by omega))
    convert hstep (b.val - a.val) (by omega) using 1; ext; dsimp; omega

/-- The fence poset $F(r/s)$ associated to an even-length continued fraction `cf : EvenCF`. -/
abbrev FencePoset (cf : EvenCF) : Type := FenceElem cf.snakeWord

/-- The fence poset $F(x)$ associated to a rational number $x > 1$. -/
abbrev RatFencePoset (x : ℚ) (hx : 1 < x) : Type := FencePoset (EvenCF.ofRat x hx)

theorem card_fencePoset (cf : EvenCF) :
    Fintype.card (FencePoset cf) = cf.totalSum - 1 := by
  have := cf.two_le_totalSum; rw [card_fenceElem, length_snakeWord]; omega

theorem card_ratFencePoset {x : ℚ} (hx : 1 < x) :
    Fintype.card (RatFencePoset x hx) = (EvenCF.ofRat x hx).totalSum - 1 :=
  card_fencePoset (EvenCF.ofRat x hx)

/-- The distributive lattice $L(r/s)$ of lower order ideals in `FencePoset cf`. -/
abbrev FenceLattice (cf : EvenCF) : Type := LowerSet (FencePoset cf)

/-- The distributive lattice $L(x)$ of lower order ideals in `RatFencePoset x hx`. -/
abbrev RatFenceLattice (x : ℚ) (hx : 1 < x) : Type := LowerSet (RatFencePoset x hx)

private def tailLowerSet {s : Step} {w : List Step}
    (I : LowerSet (FenceElem (s :: w))) : LowerSet (FenceElem w) where
  carrier := {x : FenceElem w | x.succ s ∈ I}
  lower' := by
    have hI := isLowerSet_fenceElem_iff.mp I.lower
    exact isLowerSet_fenceElem_iff.mpr fun k ↦
      ⟨fun hR hk1 ↦ (hI k.succ).1 (by simpa using hR) hk1,
       fun hU hk ↦ (hI k.succ).2 (by simpa using hU) hk⟩

private def consLowerSet {s : Step} {w : List Step} (b : Bool) (J : LowerSet (FenceElem w))
    (h0 : (s = Step.R → (0 : FenceElem w) ∈ J → b = true) ∧
      (s = Step.U → b = true → (0 : FenceElem w) ∈ J)) :
    LowerSet (FenceElem (s :: w)) where
  carrier := {z : FenceElem (s :: w) |
    if z.val = 0 then b = true
    else (⟨z.val - 1, by have := z.isLt; simp only [List.length_cons] at this; omega⟩ :
      FenceElem w) ∈ J}
  lower' := by
    rw [isLowerSet_fenceElem_iff]; intro k; cases k using Fin.cases with
    | zero =>
      refine ⟨fun hR hk1 ↦ ?_, fun hU hk0 ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hk1 ⊢
        have hk1' : (0 : FenceElem w) ∈ J := by convert hk1
        exact h0.1 (by simpa using hR) hk1'
      · simp only [Set.mem_ofPred_eq, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hk0 ⊢
        convert h0.2 (by simpa using hU) hk0
    | succ j =>
      have hJ := isLowerSet_fenceElem_iff.mp J.lower j
      refine ⟨fun hR hk1 ↦ ?_, fun hU hk0 ↦ ?_⟩
      · simp only [Set.mem_ofPred_eq, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hk1 ⊢
        exact hJ.1 (by simpa using hR) (by simpa using hk1)
      · simp only [Set.mem_ofPred_eq, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte] at hk0 ⊢
        exact hJ.2 (by simpa using hU) (by simpa using hk0)

private lemma succ_injective (s : Step) {w : List Step} :
    Function.Injective (FenceElem.succ s (w := w)) :=
  fun _ _ h ↦ FenceElem.ext (Nat.succ.inj (congrArg FenceElem.val h))

private lemma ncard_cons_of_zero_mem {s : Step} {w : List Step}
    (I : LowerSet (FenceElem (s :: w))) (h0 : (0 : FenceElem (s :: w)) ∈ I) :
    (I : Set (FenceElem (s :: w))).ncard = (tailLowerSet I : Set (FenceElem w)).ncard + 1 := by
  have heq : (I : Set (FenceElem (s :: w))) =
      insert (0 : FenceElem (s :: w)) (FenceElem.succ s '' (tailLowerSet I : Set (FenceElem w))) :=
    Set.ext fun ⟨z, hz⟩ ↦ by
      cases z with
      | zero =>
        change (⟨0, hz⟩ : FenceElem (s :: w)) ∈ I ↔ _
        have hz0 : (⟨0, hz⟩ : FenceElem (s :: w)) = 0 := rfl
        simp [hz0, h0]
      | succ n =>
        have hn : n < w.length + 1 := by simp only [List.length_cons] at hz; omega
        change (FenceElem.succ s ⟨n, hn⟩) ∈ (I : Set _) ↔ _
        simp only [Set.mem_insert_iff, FenceElem.ext_iff, FenceElem.val_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Set.mem_image, SetLike.mem_coe, false_or]
        exact ⟨fun h ↦ ⟨⟨n, hn⟩, h, rfl⟩, fun ⟨m, hm, heqm⟩ ↦ by
          obtain rfl : m = ⟨n, hn⟩ := FenceElem.ext (by simpa using heqm)
          exact hm⟩
  have hnot : (0 : FenceElem (s :: w)) ∉
      FenceElem.succ s '' (tailLowerSet I : Set (FenceElem w)) := by
    rintro ⟨x, -, hx⟩; exact Nat.succ_ne_zero x.val (congrArg FenceElem.val hx)
  rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective _ (succ_injective s)]

private lemma ncard_cons_of_zero_notMem {s : Step} {w : List Step}
    (I : LowerSet (FenceElem (s :: w))) (h0 : (0 : FenceElem (s :: w)) ∉ I) :
    (I : Set (FenceElem (s :: w))).ncard = (tailLowerSet I : Set (FenceElem w)).ncard := by
  have heq : (I : Set (FenceElem (s :: w))) =
      FenceElem.succ s '' (tailLowerSet I : Set (FenceElem w)) :=
    Set.ext fun ⟨z, hz⟩ ↦ by
      cases z with
      | zero =>
        change (⟨0, hz⟩ : FenceElem (s :: w)) ∈ I ↔ _
        have hz0 : (⟨0, hz⟩ : FenceElem (s :: w)) = 0 := rfl
        simp only [hz0, h0, Set.mem_image, SetLike.mem_coe, FenceElem.ext_iff, FenceElem.val_succ,
          FenceElem.val_zero, false_iff, not_exists, not_and]
        intro x _
        omega
      | succ n =>
        have hn : n < w.length + 1 := by simp only [List.length_cons] at hz; omega
        change (FenceElem.succ s ⟨n, hn⟩) ∈ (I : Set _) ↔ _
        simp only [Set.mem_image, SetLike.mem_coe, FenceElem.ext_iff, FenceElem.val_succ,
          Nat.add_right_cancel_iff]
        exact ⟨fun h ↦ ⟨⟨n, hn⟩, h, rfl⟩, fun ⟨m, hm, heqm⟩ ↦ by
          obtain rfl : m = ⟨n, hn⟩ := FenceElem.ext heqm
          exact hm⟩
  rw [heq, Set.ncard_image_of_injective _ (succ_injective s)]

@[instance_reducible]
private noncomputable def instDecidableZeroMem (w : List Step) :
    DecidablePred (fun I : LowerSet (FenceElem w) ↦ (0 : FenceElem w) ∈ I) :=
  fun _ ↦ Classical.propDecidable _

private noncomputable def fenceVec (w : List Step) : Fin 2 → ℤ[X] :=
  let _ := instDecidableZeroMem w
  ![∑ I : {I : LowerSet (FenceElem w) // (0 : FenceElem w) ∈ I},
      (Polynomial.X : ℤ[X]) ^ (I.1 : Set (FenceElem w)).ncard,
    ∑ I : {I : LowerSet (FenceElem w) // (0 : FenceElem w) ∉ I},
      (Polynomial.X : ℤ[X]) ^ (I.1 : Set (FenceElem w)).ncard]

private lemma sum_fenceElem_eq_add_fenceVec (w : List Step) :
    ∑ I : LowerSet (FenceElem w), (Polynomial.X : ℤ[X]) ^ (I : Set (FenceElem w)).ncard =
      fenceVec w 0 + fenceVec w 1 := by
  let _ := instDecidableZeroMem w
  exact (Fintype.sum_subtype_add_sum_subtype
    (fun I : LowerSet (FenceElem w) ↦ (0 : FenceElem w) ∈ I)
    (fun I ↦ (Polynomial.X : ℤ[X]) ^ (I : Set (FenceElem w)).ncard)).symm

private noncomputable def wordMat : List Step → Matrix (Fin 2) (Fin 2) ℤ[X]
  | [] => 1
  | Step.R :: w => qMatA * wordMat w
  | Step.U :: w => qMatB * wordMat w

private lemma wordMat_append (u v : List Step) : wordMat (u ++ v) = wordMat u * wordMat v := by
  induction u with
  | nil => simp [wordMat]
  | cons s rest ih => cases s <;> simp [wordMat, ih, Matrix.mul_assoc]

private lemma wordMat_replicate_R (n : ℕ) : wordMat (List.replicate n Step.R) = qMatA ^ n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, wordMat, ih, pow_succ']

private lemma wordMat_replicate_U (n : ℕ) : wordMat (List.replicate n Step.U) = qMatB ^ n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, wordMat, ih, pow_succ']

private lemma qMatA_mul_wordMat_snakeWord (cf : EvenCF) :
    qMatA * wordMat cf.snakeWord = cf.qMatrix := by
  induction cf using EvenCF.induction_on with
  | single a b ha hb =>
    rw [EvenCF.snakeWord_single, wordMat_append, wordMat_replicate_R, wordMat_replicate_U,
      ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel ha, EvenCF.qMatrix_single]
  | cons a b ha hb rest ih =>
    rw [EvenCF.snakeWord_cons, wordMat_append, wordMat_append, wordMat_replicate_R,
      wordMat_replicate_U, show wordMat (Step.R :: rest.snakeWord) = qMatA * wordMat rest.snakeWord
        from rfl, ih]
    simp only [← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel ha, EvenCF.qMatrix_cons]

private noncomputable def diagMatX : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of ![![Polynomial.X, 0], ![0, 1]]

private noncomputable def transMatR : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of ![![Polynomial.X, Polynomial.X], ![0, 1]]

private noncomputable def transMatU : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  Matrix.of ![![Polynomial.X, 0], ![1, 1]]

private lemma mulVec_fin_two {R : Type*} [CommSemiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :
    M *ᵥ v = ![M 0 0 * v 0 + M 0 1 * v 1, M 1 0 * v 0 + M 1 1 * v 1] := by
  funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma fenceVec_nil : fenceVec [] = diagMatX *ᵥ ![1, 1] := by
  let _ := instDecidableZeroMem []
  have h1 : ∀ x : {I : LowerSet (FenceElem []) // (0 : FenceElem []) ∈ I},
      x = ⟨⊤, trivial⟩ := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
    simp only [List.length_nil, zero_add, Nat.lt_one_iff] at hz
    subst hz
    change (⟨0, Nat.zero_lt_one⟩ : FenceElem []) ∈ I ↔ True
    rw [show (⟨0, Nat.zero_lt_one⟩ : FenceElem []) = 0 from rfl]
    exact iff_of_true hI trivial
  have h0 : ∀ x : {I : LowerSet (FenceElem []) // (0 : FenceElem []) ∉ I},
      x = ⟨⊥, False.elim⟩ := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
    simp only [List.length_nil, zero_add, Nat.lt_one_iff] at hz
    subst hz
    change (⟨0, Nat.zero_lt_one⟩ : FenceElem []) ∈ I ↔ False
    rw [show (⟨0, Nat.zero_lt_one⟩ : FenceElem []) = 0 from rfl]
    exact iff_of_false hI False.elim
  have htop : ((⊤ : LowerSet (FenceElem [])) : Set (FenceElem [])).ncard = 1 := by
    simp [Set.ncard_univ, Nat.card_eq_fintype_card, card_fenceElem]
  have hbot : ((⊥ : LowerSet (FenceElem [])) : Set (FenceElem [])).ncard = 0 := by simp
  funext i; fin_cases i
  · dsimp [fenceVec]
    rw [Finset.sum_eq_single ⟨⊤, trivial⟩ (fun x _ hx ↦ absurd (h1 x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [htop, mulVec_fin_two]; simp [diagMatX]
  · dsimp [fenceVec]
    rw [Finset.sum_eq_single ⟨⊥, False.elim⟩ (fun x _ hx ↦ absurd (h0 x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hbot, mulVec_fin_two]; simp [diagMatX]

private lemma fenceVec_cons (s : Step) (w : List Step) :
    fenceVec (s :: w) = (match s with | .R => transMatR | .U => transMatU) *ᵥ fenceVec w := by
  let _ := instDecidableZeroMem w
  let _ := instDecidableZeroMem (s :: w)
  cases s
  · let e1 : {I : LowerSet (FenceElem (Step.R :: w)) // (0 : FenceElem (Step.R :: w)) ∈ I} ≃
        LowerSet (FenceElem w) :=
      { toFun := fun I ↦ tailLowerSet I.1
        invFun := fun J ↦ ⟨consLowerSet true J ⟨fun _ _ ↦ rfl, Step.noConfusion⟩,
          by simp [consLowerSet]⟩
        left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
          cases z with
          | zero =>
            have hz0 : (⟨0, hz⟩ : FenceElem (Step.R :: w)) = 0 := rfl
            change _ ↔ (⟨0, hz⟩ : FenceElem (Step.R :: w)) ∈ I
            exact iff_of_true (by simp [consLowerSet]) (hz0 ▸ hI)
          | succ n =>
            change (⟨n + 1, hz⟩ : FenceElem (Step.R :: w)) ∈
              consLowerSet true (tailLowerSet I) ⟨fun _ _ ↦ rfl, Step.noConfusion⟩ ↔ _
            simp [consLowerSet, tailLowerSet, FenceElem.succ]
        right_inv := fun J ↦ LowerSet.ext <| Set.ext fun x ↦ by simp [tailLowerSet, consLowerSet] }
    let e0 : {I : LowerSet (FenceElem (Step.R :: w)) // (0 : FenceElem (Step.R :: w)) ∉ I} ≃
        {J : LowerSet (FenceElem w) // (0 : FenceElem w) ∉ J} :=
      { toFun := fun I ↦ ⟨tailLowerSet I.1, fun hJ ↦
          I.2 ((isLowerSet_fenceElem_iff.mp I.1.lower 0).1 rfl hJ)⟩
        invFun := fun J ↦ ⟨consLowerSet false J.1 ⟨fun _ hJ ↦ absurd hJ J.2, Step.noConfusion⟩,
          by simp [consLowerSet]⟩
        left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
          cases z with
          | zero =>
            have hz0 : (⟨0, hz⟩ : FenceElem (Step.R :: w)) = 0 := rfl
            change _ ↔ (⟨0, hz⟩ : FenceElem (Step.R :: w)) ∈ I
            exact iff_of_false (by simp [consLowerSet]) (hz0 ▸ hI)
          | succ n =>
            have hnot : (0 : FenceElem w) ∉ tailLowerSet I := fun hJ ↦
              hI ((isLowerSet_fenceElem_iff.mp I.lower 0).1 rfl hJ)
            change (⟨n + 1, hz⟩ : FenceElem (Step.R :: w)) ∈
              consLowerSet false (tailLowerSet I) ⟨fun _ hJ ↦ absurd hJ hnot, Step.noConfusion⟩ ↔ _
            simp [consLowerSet, tailLowerSet, FenceElem.succ]
        right_inv := fun ⟨J, _⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun x ↦ by
          simp [tailLowerSet, consLowerSet] }
    funext i; fin_cases i
    · change (fenceVec (Step.R :: w)) 0 = (transMatR *ᵥ fenceVec w) 0
      rw [mulVec_fin_two]
      simp only [fenceVec, transMatR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [Fintype.sum_equiv e1 _
        (fun J ↦ (Polynomial.X : ℤ[X]) ^ ((J : Set (FenceElem w)).ncard + 1))
        fun I ↦ by rw [ncard_cons_of_zero_mem I.1 I.2]; rfl]
      simp_rw [pow_succ', ← Finset.mul_sum]; rw [sum_fenceElem_eq_add_fenceVec]; dsimp [fenceVec]
      ring
    · change (fenceVec (Step.R :: w)) 1 = (transMatR *ᵥ fenceVec w) 1
      rw [mulVec_fin_two]
      simp only [fenceVec, transMatR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul]
      exact Fintype.sum_equiv e0 _ _ fun I ↦ by rw [ncard_cons_of_zero_notMem I.1 I.2]; rfl
  · let e1 : {I : LowerSet (FenceElem (Step.U :: w)) // (0 : FenceElem (Step.U :: w)) ∈ I} ≃
        {J : LowerSet (FenceElem w) // (0 : FenceElem w) ∈ J} :=
      { toFun := fun I ↦ ⟨tailLowerSet I.1, (isLowerSet_fenceElem_iff.mp I.1.lower 0).2 rfl I.2⟩
        invFun := fun J ↦ ⟨consLowerSet true J.1 ⟨Step.noConfusion, fun _ _ ↦ J.2⟩,
          by simp [consLowerSet]⟩
        left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
          cases z with
          | zero =>
            have hz0 : (⟨0, hz⟩ : FenceElem (Step.U :: w)) = 0 := rfl
            change _ ↔ (⟨0, hz⟩ : FenceElem (Step.U :: w)) ∈ I
            exact iff_of_true (by simp [consLowerSet]) (hz0 ▸ hI)
          | succ n =>
            have hmem : (0 : FenceElem w) ∈ tailLowerSet I :=
              (isLowerSet_fenceElem_iff.mp I.lower 0).2 rfl hI
            change (⟨n + 1, hz⟩ : FenceElem (Step.U :: w)) ∈
              consLowerSet true (tailLowerSet I) ⟨Step.noConfusion, fun _ _ ↦ hmem⟩ ↔ _
            simp [consLowerSet, tailLowerSet, FenceElem.succ]
        right_inv := fun ⟨J, _⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun x ↦ by
          simp [tailLowerSet, consLowerSet] }
    let e0 : {I : LowerSet (FenceElem (Step.U :: w)) // (0 : FenceElem (Step.U :: w)) ∉ I} ≃
        LowerSet (FenceElem w) :=
      { toFun := fun I ↦ tailLowerSet I.1
        invFun := fun J ↦ ⟨consLowerSet false J ⟨Step.noConfusion, fun _ hb ↦ Bool.noConfusion hb⟩,
          by simp [consLowerSet]⟩
        left_inv := fun ⟨I, hI⟩ ↦ Subtype.ext <| LowerSet.ext <| Set.ext fun ⟨z, hz⟩ ↦ by
          cases z with
          | zero =>
            have hz0 : (⟨0, hz⟩ : FenceElem (Step.U :: w)) = 0 := rfl
            change _ ↔ (⟨0, hz⟩ : FenceElem (Step.U :: w)) ∈ I
            exact iff_of_false (by simp [consLowerSet]) (hz0 ▸ hI)
          | succ n =>
            change (⟨n + 1, hz⟩ : FenceElem (Step.U :: w)) ∈
              consLowerSet false (tailLowerSet I)
                ⟨Step.noConfusion, fun _ hb ↦ Bool.noConfusion hb⟩ ↔ _
            simp [consLowerSet, tailLowerSet, FenceElem.succ]
        right_inv := fun J ↦ LowerSet.ext <| Set.ext fun x ↦ by simp [tailLowerSet, consLowerSet] }
    funext i; fin_cases i
    · change (fenceVec (Step.U :: w)) 0 = (transMatU *ᵥ fenceVec w) 0
      rw [mulVec_fin_two]
      simp only [fenceVec, transMatU, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero]
      rw [Fintype.sum_equiv e1 _
        (fun J ↦ (Polynomial.X : ℤ[X]) ^ ((J.1 : Set (FenceElem w)).ncard + 1))
        fun I ↦ by rw [ncard_cons_of_zero_mem I.1 I.2]; rfl]
      simp_rw [pow_succ', ← Finset.mul_sum]
    · change (fenceVec (Step.U :: w)) 1 = (transMatU *ᵥ fenceVec w) 1
      rw [mulVec_fin_two]
      simp only [fenceVec, transMatU, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul]
      rw [Fintype.sum_equiv e0 _ (fun J ↦ (Polynomial.X : ℤ[X]) ^ (J : Set (FenceElem w)).ncard)
        fun I ↦ by rw [ncard_cons_of_zero_notMem I.1 I.2]; rfl]
      exact sum_fenceElem_eq_add_fenceVec w

private lemma sum_fenceElem_ncard_eq (w : List Step) :
    ∑ I : LowerSet (FenceElem w), (Polynomial.X : ℤ[X]) ^ (I : Set (FenceElem w)).ncard =
      ((qMatA * wordMat w) *ᵥ ![1, 1]) 0 := by
  have hvec : ∀ u : List Step, fenceVec u = diagMatX *ᵥ (wordMat u *ᵥ ![1, 1]) := fun u ↦ by
    induction u with
    | nil => simp [fenceVec_nil, wordMat]
    | cons s rest ih =>
      rw [fenceVec_cons, ih, Matrix.mulVec_mulVec]
      cases s
      · have hc : transMatR * diagMatX = diagMatX * qMatA := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [transMatR, diagMatX, qMatA_def, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hc]; simp [wordMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · have hc : transMatU * diagMatX = diagMatX * qMatB := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [transMatU, diagMatX, qMatB_def, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hc]; simp [wordMat, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [sum_fenceElem_eq_add_fenceVec, hvec, mulVec_fin_two diagMatX, ← Matrix.mulVec_mulVec,
    mulVec_fin_two qMatA]
  simp [diagMatX, qMatA_def]

/-- The numerator polynomial $\mathcal{R}(X)$ of an even-length continued fraction `cf` is the
rank-generating function of its fence order-ideal lattice `FenceLattice cf`. -/
theorem numPoly_eq_sum_fenceLattice (cf : EvenCF) :
    cf.numPoly =
      ∑ I : FenceLattice cf, (Polynomial.X : ℤ[X]) ^ (I : Set (FencePoset cf)).ncard := by
  rw [sum_fenceElem_ncard_eq, qMatA_mul_wordMat_snakeWord, EvenCF.numPoly_def]

/-- For $x > 1$, `qRationalNum x hx` is the rank-generating function of `RatFenceLattice x hx`. -/
theorem qRationalNum_eq_sum_ratFenceLattice {x : ℚ} (hx : 1 < x) :
    qRationalNum x hx =
      ∑ I : RatFenceLattice x hx,
        (Polynomial.X : ℤ[X]) ^ (I : Set (RatFencePoset x hx)).ncard := by
  rw [qRationalNum_def, numPoly_eq_sum_fenceLattice]

/-- The coefficient of $X^k$ in `qRationalNum x hx` counts order ideals in
`RatFenceLattice x hx` of cardinality $k$. -/
theorem coeff_qRationalNum_eq_card_ratFenceLattice_rank {x : ℚ} (hx : 1 < x) (k : ℕ) :
    (qRationalNum x hx).coeff k =
      ((Finset.univ.filter fun I : RatFenceLattice x hx ↦
        (I : Set (RatFencePoset x hx)).ncard = k).card : ℤ) := by
  rw [qRationalNum_eq_sum_ratFenceLattice hx, ← Polynomial.lcoeff_apply (R := ℤ), map_sum]
  simp [Polynomial.coeff_X_pow, eq_comm]

/-- The distributive lattice $L(r/s)$ of order ideals has cardinality equal to the numerator $r$ of
the continued fraction `cf`. -/
theorem card_fenceLattice_eq_num (cf : EvenCF) :
    Fintype.card (FenceLattice cf) = cf.toRat.num.natAbs := by
  have heval := congrArg (Polynomial.eval (1 : ℤ)) (numPoly_eq_sum_fenceLattice cf)
  rw [EvenCF.eval_one_numPoly, ← Polynomial.coe_evalRingHom (1 : ℤ), map_sum] at heval
  simp only [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at heval
  have hpos : 0 < cf.toRat.num := Rat.num_pos.mpr (lt_trans zero_lt_one cf.one_lt_toRat)
  have hnat : (cf.toRat.num.natAbs : ℤ) = cf.toRat.num := Int.natAbs_of_nonneg hpos.le
  exact_mod_cast (heval.symm.trans hnat.symm)

/-- Rational-input form: $|L(x)| = r$ for any reduced rational $x = r/s > 1$. -/
theorem card_ratFenceLattice_eq_num {x : ℚ} (hx : 1 < x) :
    Fintype.card (RatFenceLattice x hx) = x.num.natAbs := by
  dsimp only [RatFenceLattice, RatFencePoset]
  rw [card_fenceLattice_eq_num, EvenCF.toRat_ofRat]

/-- The fence poset $F(7/3)$ has $4$ elements. -/
theorem card_ratFencePoset_seven_thirds :
    Fintype.card (RatFencePoset (7 / 3) (by norm_num)) = 4 := by
  rw [card_ratFencePoset, evenCF_seven_thirds]; simp

/-- The distributive lattice $L(7/3)$ of order ideals has $7$ elements. -/
theorem card_ratFenceLattice_seven_thirds :
    Fintype.card (RatFenceLattice (7 / 3) (by norm_num)) = 7 := by
  rw [card_ratFenceLattice_eq_num]; norm_num

end Papers.arxiv_2111_07912
