module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.CubeReduction

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Square Systems, Product-Space Probabilities, and Prefix-Fixing Permutation Counts

Section 3.2 square systems on `Equiv.Perm (Fin n)`, uniform and conditional product-space
probabilities over random square systems, slot-reindexing and pair-flipping symmetries, and
prefix-fixing permutation counting lemmas, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.allSquares`, `Papers.arxiv_2107_07833.SquaresCompatible`,
  `Papers.arxiv_2107_07833.pairSlot`, `Papers.arxiv_2107_07833.squareSystem`,
  `Papers.arxiv_2107_07833.symExpect₂`, `Papers.arxiv_2107_07833.symProb₂`,
  `Papers.arxiv_2107_07833.symCondProb₂`: squares, compatibility, square systems induced by
  $(a, b) \in S_n \times S_n$, and uniform/conditional probabilities over random square systems.
- `Papers.arxiv_2107_07833.liftSlotPerm`, `Papers.arxiv_2107_07833.flipSlot`,
  `Papers.arxiv_2107_07833.fixPrefixSet`: slot-reindexing permutations, pair-flipping
  involutions, and prefix-constrained permutation families used in Section 3.2.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 3.2 (`\label{sec:L0-reduction}`, lines 785–844): square systems, compatibility,
    product-space expectations/probabilities, and prefix-fixing permutation counts.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Squares, Square Systems, and Product-Space Probabilities -/

section SquareSystems

/-- The finite collection of all squares $\{a_1, a_2\} \times \{b_1, b_2\}$ on $\mathrm{Fin}\,n$,
represented as pairs of $2$-element subsets of $\mathrm{Fin}\,n$. -/
def allSquares (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ.powersetCard 2) ×ˢ (Finset.univ.powersetCard 2)

/-- Definitional unfolding of `allSquares`. -/
theorem allSquares_def (n : ℕ) :
    allSquares n = (Finset.univ.powersetCard 2) ×ˢ (Finset.univ.powersetCard 2) := by rfl

@[simp, grind =] theorem mem_allSquares_iff {n : ℕ} {σ : Finset (Fin n) × Finset (Fin n)} :
    σ ∈ allSquares n ↔ σ.1.card = 2 ∧ σ.2.card = 2 := by
  simp [allSquares_def, Finset.mem_powersetCard]

/-- The total number of squares on $\mathrm{Fin}\,n$ is $\binom{n}{2}^2$. -/
theorem card_allSquares (n : ℕ) : (allSquares n).card = Nat.choose n 2 ^ 2 := by
  simp [allSquares_def, sq]

/-- Two squares are compatible when their row pairs and column pairs are both disjoint. -/
def SquaresCompatible {n : ℕ} (σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)) : Prop :=
  Disjoint σ₁.1 σ₂.1 ∧ Disjoint σ₁.2 σ₂.2

/-- Definitional unfolding of `SquaresCompatible`. -/
theorem squaresCompatible_def {n : ℕ} (σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)) :
    SquaresCompatible σ₁ σ₂ = (Disjoint σ₁.1 σ₂.1 ∧ Disjoint σ₁.2 σ₂.2) := by rfl

@[simp, grind =] theorem squaresCompatible_iff {n : ℕ}
    {σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)} :
    SquaresCompatible σ₁ σ₂ ↔ Disjoint σ₁.1 σ₂.1 ∧ Disjoint σ₁.2 σ₂.2 := by rfl

theorem SquaresCompatible.symm {n : ℕ} {σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)}
    (h : SquaresCompatible σ₁ σ₂) : SquaresCompatible σ₂ σ₁ :=
  ⟨h.1.symm, h.2.symm⟩

theorem SquaresCompatible.ne_of_mem {n : ℕ} {σ₁ σ₂ : Finset (Fin n) × Finset (Fin n)}
    (h₁ : σ₁ ∈ allSquares n) (hc : SquaresCompatible σ₁ σ₂) : σ₁ ≠ σ₂ := by
  intro heq
  subst heq
  have h1 := (mem_allSquares_iff.mp h₁).1
  have h0 : σ₁.1 = ∅ := Disjoint.eq_bot_of_self hc.1
  simp [h0] at h1

/-- The $t$-th square $\{a(2t), a(2t + 1)\} \times \{b(2t), b(2t + 1)\}$ induced by
$(a, b) \in S_n \times S_n$. -/
def pairSlot {n : ℕ} (a b : Equiv.Perm (Fin n)) (t : Fin (n / 2)) :
    Finset (Fin n) × Finset (Fin n) :=
  ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩},
   {b ⟨2 * t.1, by omega⟩, b ⟨2 * t.1 + 1, by omega⟩})

/-- Definitional unfolding of `pairSlot`. -/
theorem pairSlot_def {n : ℕ} (a b : Equiv.Perm (Fin n)) (t : Fin (n / 2)) :
    pairSlot a b t =
      ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩},
       {b ⟨2 * t.1, by omega⟩, b ⟨2 * t.1 + 1, by omega⟩}) := by rfl

theorem pairSlot_mem_allSquares {n : ℕ} (a b : Equiv.Perm (Fin n)) (t : Fin (n / 2)) :
    pairSlot a b t ∈ allSquares n := by
  rw [mem_allSquares_iff, pairSlot_def]
  have hne : (⟨2 * t.1, by omega⟩ : Fin n) ≠ ⟨2 * t.1 + 1, by omega⟩ := by
    intro h; have := Fin.mk.inj h; omega
  exact ⟨Finset.card_pair (a.injective.ne hne), Finset.card_pair (b.injective.ne hne)⟩

theorem pairSlot_compatible_of_ne {n : ℕ} (a b : Equiv.Perm (Fin n))
    {t₁ t₂ : Fin (n / 2)} (h : t₁ ≠ t₂) :
    SquaresCompatible (pairSlot a b t₁) (pairSlot a b t₂) := by
  have hne : t₁.1 ≠ t₂.1 := fun e ↦ h (Fin.ext e)
  rw [squaresCompatible_iff, pairSlot_def, pairSlot_def]
  refine ⟨Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with e | e <;>
      have := Fin.mk.inj (a.injective e) <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with e | e <;>
      have := Fin.mk.inj (b.injective e) <;> omega

theorem pairSlot_injective {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    Function.Injective (pairSlot a b) := by
  intro t₁ t₂ h
  by_contra hne
  exact (pairSlot_compatible_of_ne a b hne).ne_of_mem (pairSlot_mem_allSquares a b t₁) h

/-- The square system of $\lfloor n / 2 \rfloor$ compatible squares determined by
$(a, b) \in S_n \times S_n$. -/
def squareSystem {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.image (pairSlot a b)

/-- Definitional unfolding of `squareSystem`. -/
theorem squareSystem_def {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    squareSystem a b = Finset.univ.image (pairSlot a b) := by rfl

@[simp, grind =] theorem mem_squareSystem_iff {n : ℕ} {a b : Equiv.Perm (Fin n)}
    {σ : Finset (Fin n) × Finset (Fin n)} :
    σ ∈ squareSystem a b ↔ ∃ t : Fin (n / 2), pairSlot a b t = σ := by
  simp [squareSystem_def]

theorem squareSystem_subset_allSquares {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    squareSystem a b ⊆ allSquares n := fun σ hσ ↦ by
  obtain ⟨t, rfl⟩ := mem_squareSystem_iff.mp hσ
  exact pairSlot_mem_allSquares a b t

@[simp] theorem card_squareSystem {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    (squareSystem a b).card = n / 2 := by
  rw [squareSystem_def, Finset.card_image_of_injective _ (pairSlot_injective a b),
    Finset.card_univ, Fintype.card_fin]

/-- Uniform expectation over independent random permutations $(a, b) \in S_n \times S_n$. -/
def symExpect₂ {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) : ℝ :=
  symExpect (fun a ↦ symExpect (fun b ↦ F a b))

/-- Definitional unfolding of `symExpect₂`. -/
theorem symExpect₂_def {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    symExpect₂ F = symExpect (fun a ↦ symExpect (fun b ↦ F a b)) := by rfl

/-- Uniform probability over independent random permutations $(a, b) \in S_n \times S_n$. -/
def symProb₂ {n : ℕ} (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) : ℝ :=
  symExpect₂ (fun a b ↦ by classical exact if P a b then 1 else 0)

/-- Definitional unfolding of `symProb₂`. -/
theorem symProb₂_def {n : ℕ} (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    symProb₂ P = symExpect₂ (fun a b ↦ by classical exact if P a b then 1 else 0) := by rfl

/-- Conditional probability $\Pr_{(a, b)}[P(a, b) \mid Q(a, b)]$ on $S_n \times S_n$. -/
def symCondProb₂ {n : ℕ} (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) : ℝ :=
  symProb₂ (fun a b ↦ P a b ∧ Q a b) / symProb₂ Q

/-- Definitional unfolding of `symCondProb₂`. -/
theorem symCondProb₂_def {n : ℕ} (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    symCondProb₂ P Q = symProb₂ (fun a b ↦ P a b ∧ Q a b) / symProb₂ Q := by rfl

theorem symExpect₂_nonneg {n : ℕ} {F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ}
    (hF : ∀ a b, 0 ≤ F a b) : 0 ≤ symExpect₂ F :=
  symExpect_nonneg fun a ↦ symExpect_nonneg fun b ↦ hF a b

theorem symExpect₂_mono {n : ℕ} {F G : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ}
    (h : ∀ a b, F a b ≤ G a b) : symExpect₂ F ≤ symExpect₂ G :=
  symExpect_mono fun a ↦ symExpect_mono fun b ↦ h a b

theorem symExpect₂_const {n : ℕ} (c : ℝ) :
    symExpect₂ (fun _ _ : Equiv.Perm (Fin n) ↦ c) = c := by
  simp [symExpect₂_def]

theorem symExpect₂_add {n : ℕ} (F G : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    symExpect₂ (fun a b ↦ F a b + G a b) = symExpect₂ F + symExpect₂ G := by
  simp only [symExpect₂_def, symExpect_add]

theorem symExpect₂_smul {n : ℕ} (c : ℝ) (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    symExpect₂ (fun a b ↦ c * F a b) = c * symExpect₂ F := by
  simp only [symExpect₂_def, symExpect_smul]

theorem symExpect₂_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    symExpect₂ (fun a b ↦ ∑ i ∈ s, F i a b) = ∑ i ∈ s, symExpect₂ (F i) := by
  simp only [symExpect₂_def, symExpect_sum]

theorem symProb₂_nonneg {n : ℕ} (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    0 ≤ symProb₂ P :=
  symExpect₂_nonneg fun _ _ ↦ by split_ifs <;> norm_num

theorem symProb₂_mono {n : ℕ} {P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop}
    (h : ∀ a b, P a b → Q a b) : symProb₂ P ≤ symProb₂ Q :=
  symExpect₂_mono fun a b ↦ by
    by_cases hp : P a b
    · simp [hp, h a b hp]
    · split_ifs <;> norm_num

theorem symExpect₂_eq_sum_div {n : ℕ} (F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ) :
    symExpect₂ F =
      (∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), F p.1 p.2) /
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2) := by
  rw [symExpect₂_def]
  simp only [symExpect_apply, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc, ← sq, inv_pow,
    Fintype.sum_prod_type']
  congr 1
  · exact Finset.sum_congr (by convert rfl) fun _ _ ↦
      Finset.sum_congr (by convert rfl) fun _ _ ↦ rfl
  · congr 2; exact_mod_cast (Fintype.card_eq_nat_card.trans Fintype.card_eq_nat_card.symm)

theorem symProb₂_eq_card_div {n : ℕ} (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop)
    [DecidablePred fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P p.1 p.2] :
    symProb₂ P =
      ((Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
          P p.1 p.2).card : ℝ) / ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) ^ 2) := by
  classical
  rw [symProb₂_def, symExpect₂_eq_sum_div]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : P p.1 p.2 <;> simp [h]

end SquareSystems

/-! ### Binomial Identities, Slot Symmetries, and Prefix-Fixing Permutation Counts -/

section PrefixCounting

theorem two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel']
  exact Nat.even_mul_pred_self m |>.two_dvd

theorem factorial_eq_two_mul_choose_two (n : ℕ) (hn : 2 ≤ n) :
    n.factorial = (2 * n.choose 2) * (n - 2).factorial := by
  rw [two_mul_choose_two]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show r + 2 - 1 = r + 1 by omega, show r + 2 - 2 = r by omega]
  simp only [Nat.factorial_succ]; ring

theorem factorial_eq_four_mul_choose_two (n : ℕ) (hn : 4 ≤ n) :
    n.factorial = (4 * n.choose 2 * (n - 2).choose 2) * (n - 4).factorial := by
  have h1 := factorial_eq_two_mul_choose_two n (by omega)
  have h2 := factorial_eq_two_mul_choose_two (n - 2) (by omega)
  rw [h1, h2, show n - 2 - 2 = n - 4 by omega]; ring

theorem choose_two_le_six_mul (n : ℕ) (hn : 4 ≤ n) :
    (Nat.choose n 2 : ℝ) ≤ 6 * (Nat.choose (n - 2) 2 : ℝ) := by
  have hnat : 2 * n.choose 2 ≤ 6 * (2 * (n - 2).choose 2) := by
    rw [two_mul_choose_two, two_mul_choose_two]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show r + 4 - 1 = r + 3 by omega, show r + 4 - 2 = r + 2 by omega,
      show r + 2 - 1 = r + 1 by omega]
    nlinarith
  have hreal : (2 : ℝ) * (Nat.choose n 2 : ℝ) ≤ 6 * (2 * (Nat.choose (n - 2) 2 : ℝ)) := by
    exact_mod_cast hnat
  linarith

theorem choose_two_le_fifteen_mul (n : ℕ) (hn : 6 ≤ n) :
    (Nat.choose n 2 : ℝ) ≤ 15 * (Nat.choose (n - 4) 2 : ℝ) := by
  have hnat : 2 * n.choose 2 ≤ 15 * (2 * (n - 4).choose 2) := by
    rw [two_mul_choose_two, two_mul_choose_two]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show r + 6 - 1 = r + 5 by omega, show r + 6 - 4 = r + 2 by omega,
      show r + 2 - 1 = r + 1 by omega]
    nlinarith
  have hreal : (2 : ℝ) * (Nat.choose n 2 : ℝ) ≤ 15 * (2 * (Nat.choose (n - 4) 2 : ℝ)) := by
    exact_mod_cast hnat
  linarith

private def liftSlotFun {n : ℕ} (p : Equiv.Perm (Fin (n / 2))) (k : Fin n) : Fin n :=
  if h : k.1 / 2 < n / 2 then ⟨2 * (p ⟨k.1 / 2, h⟩).1 + k.1 % 2, by omega⟩ else k

/-- Lift a permutation of the $\lfloor n / 2 \rfloor$ pair slots to a permutation of
$\mathrm{Fin}\,n$ preserving parity inside each slot and fixing the last element when $n$ is
odd. -/
def liftSlotPerm {n : ℕ} (p : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) where
  toFun := liftSlotFun p
  invFun := liftSlotFun p.symm
  left_inv k := by
    by_cases h : k.1 / 2 < n / 2
    · have h1 : liftSlotFun p k = ⟨2 * (p ⟨k.1 / 2, h⟩).1 + k.1 % 2, by omega⟩ := by
        simp [liftSlotFun, h]
      have h2 : (2 * (p ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 < n / 2 := by omega
      have hfin : (⟨(2 * (p ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2, h2⟩ : Fin (n / 2)) =
          p ⟨k.1 / 2, h⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; apply Fin.ext
      simp only [liftSlotFun, h2, ↓reduceDIte, hfin, p.symm_apply_apply]
      omega
    · simp [liftSlotFun, h]
  right_inv k := by
    by_cases h : k.1 / 2 < n / 2
    · have h1 : liftSlotFun p.symm k =
          ⟨2 * (p.symm ⟨k.1 / 2, h⟩).1 + k.1 % 2, by omega⟩ := by
        simp [liftSlotFun, h]
      have h2 : (2 * (p.symm ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2 < n / 2 := by omega
      have hfin : (⟨(2 * (p.symm ⟨k.1 / 2, h⟩).1 + k.1 % 2) / 2, h2⟩ : Fin (n / 2)) =
          p.symm ⟨k.1 / 2, h⟩ := Fin.ext (by dsimp only; omega)
      rw [h1]; apply Fin.ext
      simp only [liftSlotFun, h2, ↓reduceDIte, hfin, p.apply_symm_apply]
      omega
    · simp [liftSlotFun, h]

theorem liftSlotPerm_symm {n : ℕ} (p : Equiv.Perm (Fin (n / 2))) :
    (liftSlotPerm p).symm = liftSlotPerm p.symm := by rfl

theorem liftSlotPerm_even {n : ℕ} (p : Equiv.Perm (Fin (n / 2))) (t : Fin (n / 2)) :
    liftSlotPerm p ⟨2 * t.1, by omega⟩ = ⟨2 * (p t).1, by omega⟩ := by
  change liftSlotFun p ⟨2 * t.1, by omega⟩ = _
  have h : (2 * t.1) / 2 < n / 2 := by omega
  have hfin : (⟨(2 * t.1) / 2, h⟩ : Fin (n / 2)) = t := Fin.ext (by dsimp only; omega)
  apply Fin.ext; simp only [liftSlotFun, h, ↓reduceDIte, hfin]; omega

theorem liftSlotPerm_odd {n : ℕ} (p : Equiv.Perm (Fin (n / 2))) (t : Fin (n / 2)) :
    liftSlotPerm p ⟨2 * t.1 + 1, by omega⟩ = ⟨2 * (p t).1 + 1, by omega⟩ := by
  change liftSlotFun p ⟨2 * t.1 + 1, by omega⟩ = _
  have h : (2 * t.1 + 1) / 2 < n / 2 := by omega
  have hfin : (⟨(2 * t.1 + 1) / 2, h⟩ : Fin (n / 2)) = t := Fin.ext (by dsimp only; omega)
  apply Fin.ext; simp only [liftSlotFun, h, ↓reduceDIte, hfin]; omega

theorem pairSlot_liftSlotPerm {n : ℕ} (p : Equiv.Perm (Fin (n / 2)))
    (a b : Equiv.Perm (Fin n)) (t : Fin (n / 2)) :
    pairSlot ((liftSlotPerm p).trans a) ((liftSlotPerm p).trans b) t = pairSlot a b (p t) := by
  simp only [pairSlot_def, Equiv.trans_apply, liftSlotPerm_even, liftSlotPerm_odd]

theorem squareSystem_liftSlotPerm {n : ℕ} (p : Equiv.Perm (Fin (n / 2)))
    (a b : Equiv.Perm (Fin n)) :
    squareSystem ((liftSlotPerm p).trans a) ((liftSlotPerm p).trans b) = squareSystem a b := by
  ext σ
  simp only [mem_squareSystem_iff, pairSlot_liftSlotPerm]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨p t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨p.symm t, by simpa using ht⟩⟩

/-- Swap elements within each pair slot according to the Boolean vector $s$, leaving every
induced square invariant. -/
def flipSlot {n : ℕ} (s : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  pairSwapPerm n s

/-- Definitional unfolding of `flipSlot`. -/
theorem flipSlot_def {n : ℕ} (s : Fin (n / 2) → Bool) :
    flipSlot s = pairSwapPerm n s := by rfl

theorem flipSlot_symm {n : ℕ} (s : Fin (n / 2) → Bool) :
    (flipSlot s).symm = flipSlot s := by
  refine Equiv.ext fun k ↦ ?_
  rw [Equiv.symm_apply_eq]
  by_cases h : k.1 / 2 < n / 2
  · let t : Fin (n / 2) := ⟨k.1 / 2, h⟩
    rcases show k = ⟨2 * t.1, by omega⟩ ∨ k = ⟨2 * t.1 + 1, by omega⟩ by
        rcases Nat.mod_two_eq_zero_or_one k.1 with hm | hm
        · exact Or.inl (Fin.ext (by dsimp [t]; omega))
        · exact Or.inr (Fin.ext (by dsimp [t]; omega))
      with hk | hk
    · rw [hk]; simp only [flipSlot_def, pairSwapPerm_apply_even]
      cases hst : s t <;> simp [hst, pairSwapPerm_apply_even, pairSwapPerm_apply_odd]
    · rw [hk]; simp only [flipSlot_def, pairSwapPerm_apply_odd]
      cases hst : s t <;> simp [hst, pairSwapPerm_apply_even, pairSwapPerm_apply_odd]
  · simp [flipSlot_def, pairSwapPerm_apply_of_not_lt n s h]

theorem pairSlot_flipSlot {n : ℕ} (sa sb : Fin (n / 2) → Bool)
    (a b : Equiv.Perm (Fin n)) (t : Fin (n / 2)) :
    pairSlot ((flipSlot sa).trans a) ((flipSlot sb).trans b) t = pairSlot a b t := by
  simp only [pairSlot_def, Equiv.trans_apply, flipSlot_def, pairSwapPerm_apply_even,
    pairSwapPerm_apply_odd]
  cases sa t <;> cases sb t <;> simp [Finset.pair_comm]

theorem squareSystem_flipSlot {n : ℕ} (sa sb : Fin (n / 2) → Bool)
    (a b : Equiv.Perm (Fin n)) :
    squareSystem ((flipSlot sa).trans a) ((flipSlot sb).trans b) = squareSystem a b := by
  ext σ; simp only [mem_squareSystem_iff, pairSlot_flipSlot]

/-- The set of permutations of $\mathrm{Fin}\,n$ whose first $k$ values agree with $g$. -/
def fixPrefixSet {n k : ℕ} (hk : k ≤ n) (g : Fin k → Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun a ↦ ∀ i : Fin k, a ⟨i.1, by omega⟩ = g i

/-- Definitional unfolding of `fixPrefixSet`. -/
theorem fixPrefixSet_def {n k : ℕ} (hk : k ≤ n) (g : Fin k → Fin n) :
    fixPrefixSet hk g = Finset.univ.filter fun a ↦ ∀ i : Fin k, a ⟨i.1, by omega⟩ = g i := by rfl

theorem mem_fixPrefixSet_iff {n k : ℕ} {hk : k ≤ n} {g : Fin k → Fin n}
    {a : Equiv.Perm (Fin n)} :
    a ∈ fixPrefixSet hk g ↔ ∀ i : Fin k, a ⟨i.1, by omega⟩ = g i := by
  simp [fixPrefixSet_def]

private def fixPrefixStepEquiv {n k : ℕ} (hk1 : k + 1 ≤ n) (g : Fin (k + 1) → Fin n)
    (hg : Function.Injective g) :
    {a : Equiv.Perm (Fin n) // a ∈ fixPrefixSet (by omega : k ≤ n) (g ∘ Fin.castSucc)} ≃
      {a : Equiv.Perm (Fin n) // a ∈ fixPrefixSet hk1 g} × {v : Fin n // k ≤ v.1} where
  toFun a :=
    let kFin : Fin n := ⟨k, by omega⟩
    let v : Fin n := a.1.symm (g (Fin.last k))
    have hv : k ≤ v.1 := by
      by_contra hlt
      have hmem := mem_fixPrefixSet_iff.mp a.2 ⟨v.1, by omega⟩
      have hv_eq : (⟨v.1, by omega⟩ : Fin n) = v := Fin.ext rfl
      rw [hv_eq, Function.comp_apply, Equiv.apply_symm_apply] at hmem
      have hidx := Fin.ext_iff.mp (hg hmem); dsimp at hidx; omega
    let a' : Equiv.Perm (Fin n) := (Equiv.swap kFin v).trans a.1
    have ha' : a' ∈ fixPrefixSet hk1 g := by
      rw [mem_fixPrefixSet_iff]; intro i
      by_cases hi : i.1 < k
      · have hne1 : (⟨i.1, by omega⟩ : Fin n) ≠ kFin := fun e ↦ by
          have := Fin.mk.inj e; omega
        have hne2 : (⟨i.1, by omega⟩ : Fin n) ≠ v := fun e ↦ by
          have := congrArg Fin.val e; dsimp at this; omega
        dsimp only [a']
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hmem := mem_fixPrefixSet_iff.mp a.2 ⟨i.1, hi⟩
        have hfi : (⟨i.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
        simpa [Fin.castSucc, hfi] using hmem
      · have hik : i = Fin.last k := Fin.ext (by dsimp [Fin.last]; omega)
        subst hik; dsimp only [a', kFin, Fin.last]
        rw [Equiv.trans_apply, Equiv.swap_apply_left]
        exact Equiv.apply_symm_apply a.1 (g (Fin.last k))
    (⟨a', ha'⟩, ⟨v, hv⟩)
  invFun p :=
    let kFin : Fin n := ⟨k, by omega⟩
    let a : Equiv.Perm (Fin n) := (Equiv.swap kFin p.2.1).trans p.1.1
    have ha : a ∈ fixPrefixSet (by omega : k ≤ n) (g ∘ Fin.castSucc) := by
      rw [mem_fixPrefixSet_iff]; intro i
      have hne1 : (⟨i.1, by omega⟩ : Fin n) ≠ kFin := fun e ↦ by
        have := Fin.mk.inj e; omega
      have hne2 : (⟨i.1, by omega⟩ : Fin n) ≠ p.2.1 := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; have := p.2.2; omega
      dsimp only [a]; rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact mem_fixPrefixSet_iff.mp p.1.2 (Fin.castSucc i)
    ⟨a, ha⟩
  left_inv a := by
    apply Subtype.ext; ext j; simp only [Equiv.trans_apply, Equiv.swap_apply_self]
  right_inv p := by
    have hk_eq : p.1.1 ⟨k, by omega⟩ = g (Fin.last k) :=
      mem_fixPrefixSet_iff.mp p.1.2 (Fin.last k)
    have hv : ((Equiv.swap (⟨k, by omega⟩ : Fin n) p.2.1).trans p.1.1).symm
        (g (Fin.last k)) = p.2.1 := by
      rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.swap_apply_right, hk_eq]
    apply Prod.ext
    · apply Subtype.ext; ext j; dsimp only
      rw [hv, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_self]
    · exact Subtype.ext hv

private lemma fixPrefixStepEquiv_eq_of_ne {n k : ℕ} (hk1 : k + 1 ≤ n) (g : Fin (k + 1) → Fin n)
    (hg : Function.Injective g)
    (a : {a : Equiv.Perm (Fin n) // a ∈ fixPrefixSet (by omega : k ≤ n) (g ∘ Fin.castSucc)})
    {j : Fin n} (hj1 : j.1 ≠ k) (hj2 : j ≠ (fixPrefixStepEquiv hk1 g hg a).2.1) :
    (fixPrefixStepEquiv hk1 g hg a).1.1 j = a.1 j := by
  dsimp only [fixPrefixStepEquiv, Equiv.coe_fn_mk] at hj2 ⊢
  rw [Equiv.trans_apply,
    Equiv.swap_apply_of_ne_of_ne (fun e ↦ hj1 (congrArg Fin.val e)) hj2]

theorem card_fixPrefixSet {n k : ℕ} (hk : k ≤ n) (g : Fin k → Fin n)
    (hg : Function.Injective g) :
    (fixPrefixSet hk g).card = (n - k).factorial := by
  induction k with
  | zero =>
    have huniv : fixPrefixSet hk g = Finset.univ := by ext a; simp [mem_fixPrefixSet_iff]
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.sub_zero]
  | succ k ih =>
    have hg0 : Function.Injective (g ∘ Fin.castSucc) := hg.comp (Fin.castSucc_injective k)
    have hcard := Fintype.card_congr (fixPrefixStepEquiv hk g hg)
    simp only [Fintype.card_coe, Fintype.card_prod] at hcard
    have htail : Fintype.card {v : Fin n // k ≤ v.1} = n - k := by
      rw [Fintype.card_subtype]
      have hbij :
          (Finset.univ.filter fun v : Fin n ↦ k ≤ v.1).card = (Finset.Ico k n).card := by
        refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) ?_
        · exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩
        · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [ih (by omega) (g ∘ Fin.castSucc) hg0, htail] at hcard
    have hfac : (n - k).factorial = (n - (k + 1)).factorial * (n - k) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ, mul_comm]
    rw [hfac] at hcard
    exact Nat.eq_of_mul_eq_mul_right (by omega) hcard.symm

theorem exists_fixPrefixEquiv {n k : ℕ} (hk : k ≤ n) (g : Fin k → Fin n)
    (hg : Function.Injective g) :
    ∃ (e : Equiv.Perm (Fin n) ≃
        {a : Equiv.Perm (Fin n) // a ∈ fixPrefixSet hk g} ×
          {w : Fin k → Fin n // ∀ i : Fin k, i.1 ≤ (w i).1}),
      ∀ (a : Equiv.Perm (Fin n)) (j : Fin n),
        k ≤ j.1 → (∀ i : Fin k, (e a).2.1 i ≠ j) → (e a).1.1 j = a j := by
  induction k with
  | zero =>
    have huniv : ∀ a : Equiv.Perm (Fin n), a ∈ fixPrefixSet hk g := fun a ↦ by
      rw [mem_fixPrefixSet_iff]; intro i; exact i.elim0
    refine ⟨{
      toFun := fun a ↦ (⟨a, huniv a⟩, ⟨Fin.elim0, fun i ↦ i.elim0⟩)
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext (funext fun i ↦ i.elim0))
    }, fun _ _ _ _ ↦ rfl⟩
  | succ k ih =>
    have hg0 : Function.Injective (g ∘ Fin.castSucc) := hg.comp (Fin.castSucc_injective k)
    obtain ⟨e₀, he₀⟩ := ih (by omega) (g ∘ Fin.castSucc) hg0
    let step := fixPrefixStepEquiv hk g hg
    let tailEquiv :
        ({w : Fin k → Fin n // ∀ i : Fin k, i.1 ≤ (w i).1} × {v : Fin n // k ≤ v.1}) ≃
          {w : Fin (k + 1) → Fin n // ∀ i : Fin (k + 1), i.1 ≤ (w i).1} :=
      { toFun := fun ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ ↦
          ⟨Fin.snoc w v,
            fun i ↦ Fin.lastCases (by simpa using hv) (fun j ↦ by simpa using hw j) i⟩
        invFun := fun ⟨w, hw⟩ ↦
          (⟨w ∘ Fin.castSucc, fun i ↦ hw (Fin.castSucc i)⟩,
            ⟨w (Fin.last k), hw (Fin.last k)⟩)
        left_inv := fun ⟨⟨w, _⟩, ⟨v, _⟩⟩ ↦
          Prod.ext (Subtype.ext (funext fun i ↦ by simp)) (Subtype.ext (by simp))
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦
          Fin.lastCases (by simp) (fun j ↦ by simp) i) }
    let e : Equiv.Perm (Fin n) ≃
        {a : Equiv.Perm (Fin n) // a ∈ fixPrefixSet hk g} ×
          {w : Fin (k + 1) → Fin n // ∀ i : Fin (k + 1), i.1 ≤ (w i).1} :=
      e₀.trans <| (Equiv.prodCongr step (Equiv.refl _)).trans <|
        (Equiv.prodAssoc _ _ _).trans <|
          Equiv.prodCongr (Equiv.refl _) ((Equiv.prodComm _ _).trans tailEquiv)
    refine ⟨e, fun a j hj hne ↦ ?_⟩
    have hw_eq : (e a).2.1 = Fin.snoc (e₀ a).2.1 (step (e₀ a).1).2.1 := rfl
    have hne_last : j ≠ (step (e₀ a).1).2.1 := fun heq ↦ by
      have h := hne (Fin.last k); rw [hw_eq, Fin.snoc_last] at h; exact h heq.symm
    have hne_init : ∀ i : Fin k, (e₀ a).2.1 i ≠ j := fun i ↦ by
      have h := hne (Fin.castSucc i); rwa [hw_eq, Fin.snoc_castSucc] at h
    have h1 : (e a).1.1 j = (step (e₀ a).1).1.1 j := rfl
    rw [h1, fixPrefixStepEquiv_eq_of_ne hk g hg (e₀ a).1 (by omega) hne_last]
    exact he₀ a j (by omega) hne_init

private lemma card_fixPrefixSet_pair_ordered {n k : ℕ} (hk2 : k + 2 ≤ n) (g : Fin k → Fin n)
    (hg : Function.Injective g) {u v x y : Fin n} (huv : u ≠ v) (hu : k ≤ u.1) (hv : k ≤ v.1)
    (hxy : x ≠ y) :
    ((fixPrefixSet (by omega : k ≤ n) g).filter fun a ↦ a u = x ∧ a v = y).card ≤
      (n - (k + 2)).factorial := by
  by_cases hmem : (∃ i : Fin k, g i = x) ∨ (∃ i : Fin k, g i = y)
  · suffices h0 :
        ((fixPrefixSet (by omega : k ≤ n) g).filter fun a ↦ a u = x ∧ a v = y) = ∅ by
      rw [h0, Finset.card_empty]; exact Nat.zero_le _
    ext a
    simp only [Finset.mem_filter, mem_fixPrefixSet_iff, Finset.notMem_empty, iff_false, not_and]
    intro ha hax hay
    rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
    · have hval := congrArg Fin.val (a.injective ((ha i).trans (hi.trans hax.symm)))
      dsimp at hval; omega
    · have hval := congrArg Fin.val (a.injective ((ha i).trans (hi.trans hay.symm)))
      dsimp at hval; omega
  · push Not at hmem
    obtain ⟨hx_not, hy_not⟩ := hmem
    let τ₁ : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ u
    let v' : Fin n := τ₁.symm v
    have hv' : k + 1 ≤ v'.1 := by
      have hne_k : v' ≠ ⟨k, by omega⟩ := fun e ↦ by
        have := congrArg τ₁ e
        simp only [v', Equiv.apply_symm_apply, τ₁, Equiv.swap_apply_left] at this
        exact huv this.symm
      have hge_k : k ≤ v'.1 := by
        by_contra hlt
        have hfix : τ₁ v' = v' := Equiv.swap_apply_of_ne_of_ne
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; omega)
        simp only [v', Equiv.apply_symm_apply] at hfix
        rw [hfix] at hv; omega
      have hval_ne : v'.1 ≠ k := fun e ↦ hne_k (Fin.ext e)
      omega
    let τ : Equiv.Perm (Fin n) := (Equiv.swap ⟨k + 1, by omega⟩ v').trans τ₁
    have hτ_lt : ∀ i : Fin k, τ ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := fun i ↦ by
      have h1 : Equiv.swap (⟨k + 1, by omega⟩ : Fin n) v' ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne
          (fun e ↦ by have := Fin.mk.inj e; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
      have h2 : τ₁ ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne
          (fun e ↦ by have := Fin.mk.inj e; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
      dsimp only [τ]; rw [Equiv.trans_apply, h1, h2]
    have hτ_k : τ ⟨k, by omega⟩ = u := by
      have h1 : Equiv.swap (⟨k + 1, by omega⟩ : Fin n) v' ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
        Equiv.swap_apply_of_ne_of_ne
          (fun e ↦ by have := Fin.mk.inj e; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
      dsimp only [τ]; rw [Equiv.trans_apply, h1]; exact Equiv.swap_apply_left _ _
    have hτ_k1 : τ ⟨k + 1, by omega⟩ = v := by
      dsimp only [τ]
      rw [Equiv.trans_apply, Equiv.swap_apply_left]
      exact Equiv.apply_symm_apply τ₁ v
    let g₁ : Fin (k + 1) → Fin n := Fin.snoc g x
    let g₂ : Fin (k + 2) → Fin n := Fin.snoc g₁ y
    have hg₁ : Function.Injective g₁ := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · rfl
      · simp only [g₁, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (hx_not j')
      · simp only [g₁, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij (hx_not i')
      · simp only [g₁, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hg hij)
    have hg₂ : Function.Injective g₂ := by
      intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
        intro hij
      · rfl
      · simp only [g₂, Fin.snoc_last, Fin.snoc_castSucc] at hij
        revert hij
        refine Fin.lastCases ?_ (fun j'' ↦ ?_) j' <;> intro h
        · simp only [g₁, Fin.snoc_last] at h; exact absurd h.symm hxy
        · simp only [g₁, Fin.snoc_castSucc] at h; exact absurd h.symm (hy_not j'')
      · simp only [g₂, Fin.snoc_last, Fin.snoc_castSucc] at hij
        revert hij
        refine Fin.lastCases ?_ (fun i'' ↦ ?_) i' <;> intro h
        · simp only [g₁, Fin.snoc_last] at h; exact absurd h hxy
        · simp only [g₁, Fin.snoc_castSucc] at h; exact absurd h (hy_not i'')
      · simp only [g₂, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hg₁ hij)
    have hcard_eq :
        ((fixPrefixSet (by omega : k ≤ n) g).filter fun a ↦ a u = x ∧ a v = y).card =
          (fixPrefixSet hk2 g₂).card := by
      refine Finset.card_bij (fun a _ ↦ τ.trans a) (fun a ha ↦ ?_)
        (fun _ _ _ _ h ↦ Equiv.ext fun z ↦ by
          simpa using congrArg (fun p : Equiv.Perm (Fin n) ↦ p (τ.symm z)) h)
        (fun a' ha' ↦ ?_)
      · obtain ⟨hfix, hax, hay⟩ := Finset.mem_filter.mp ha
        rw [mem_fixPrefixSet_iff] at hfix ⊢
        intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [g₂, Fin.snoc_last, Equiv.trans_apply, Fin.val_last]; rw [hτ_k1, hay]
        · refine Fin.lastCases ?_ (fun i'' ↦ ?_) i'
          · simp only [g₂, g₁, Fin.snoc_castSucc, Fin.snoc_last, Equiv.trans_apply,
              Fin.val_castSucc, Fin.val_last]
            rw [hτ_k, hax]
          · simp only [g₂, g₁, Fin.snoc_castSucc, Equiv.trans_apply, Fin.val_castSucc]
            rw [hτ_lt i'', hfix i'']
      · refine ⟨τ.symm.trans a', ?_, Equiv.ext fun z ↦ by simp⟩
        rw [Finset.mem_filter, mem_fixPrefixSet_iff]
        rw [mem_fixPrefixSet_iff] at ha'
        refine ⟨fun i ↦ ?_, ?_, ?_⟩
        · have h1 := ha' (Fin.castSucc (Fin.castSucc i))
          simp only [g₂, g₁, Fin.snoc_castSucc, Fin.val_castSucc] at h1
          rw [Equiv.trans_apply, ← hτ_lt i, Equiv.symm_apply_apply, h1]
        · have h1 := ha' (Fin.castSucc (Fin.last k))
          simp only [g₂, g₁, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
            Fin.val_last] at h1
          rw [Equiv.trans_apply, ← hτ_k, Equiv.symm_apply_apply, h1]
        · have h1 := ha' (Fin.last (k + 1))
          simp only [g₂, Fin.snoc_last, Fin.val_last] at h1
          rw [Equiv.trans_apply, ← hτ_k1, Equiv.symm_apply_apply, h1]
    rw [hcard_eq, card_fixPrefixSet hk2 g₂ hg₂]

theorem card_fixPrefixSet_slot_hit_le {n k : ℕ} (hk2 : k + 2 ≤ n)
    (ga gb : Fin k → Fin n) (hga : Function.Injective ga) (hgb : Function.Injective gb)
    (t : Fin (n / 2)) (ht : k ≤ 2 * t.1) (R : Finset (Finset (Fin n) × Finset (Fin n)))
    (hR : R ⊆ allSquares n) :
    (((fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
        fun p ↦ pairSlot p.1 p.2 t ∈ R).card : ℝ) ≤
      ((fixPrefixSet (by omega : k ≤ n) ga).card : ℝ) *
        ((fixPrefixSet (by omega : k ≤ n) gb).card : ℝ) *
        ((R.card : ℝ) / ((Nat.choose (n - k) 2 : ℝ) ^ 2)) := by
  have hsingle : ∀ τ ∈ allSquares n,
      (((fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
          fun p ↦ pairSlot p.1 p.2 t = τ).card : ℝ) ≤
        ((fixPrefixSet (by omega : k ≤ n) ga).card : ℝ) *
          ((fixPrefixSet (by omega : k ≤ n) gb).card : ℝ) /
          ((Nat.choose (n - k) 2 : ℝ) ^ 2) := by
    intro τ hτ
    obtain ⟨x₁, x₂, hx, hx_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hτ).1
    obtain ⟨y₁, y₂, hy, hy_eq⟩ := Finset.card_eq_two.mp (mem_allSquares_iff.mp hτ).2
    have hτ_eq : τ = ({x₁, x₂}, {y₁, y₂}) := Prod.ext hx_eq hy_eq
    subst hτ_eq
    have huv : (⟨2 * t.1, by omega⟩ : Fin n) ≠ ⟨2 * t.1 + 1, by omega⟩ := fun e ↦ by
      have := Fin.mk.inj e; omega
    have hprod_eq :
        ((fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
            fun p ↦ pairSlot p.1 p.2 t = ({x₁, x₂}, {y₁, y₂})) =
          ((fixPrefixSet (by omega : k ≤ n) ga).filter
              fun a ↦ ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
                {x₁, x₂}) ×ˢ
          ((fixPrefixSet (by omega : k ≤ n) gb).filter
              fun b ↦ ({b ⟨2 * t.1, by omega⟩, b ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
                {y₁, y₂}) := by
      ext ⟨a, b⟩; simp [pairSlot_def, Prod.ext_iff, and_assoc, and_left_comm]
    have hpair_le : ∀ (g : Fin k → Fin n) (hg : Function.Injective g) (z₁ z₂ : Fin n), z₁ ≠ z₂ →
        ((fixPrefixSet (by omega : k ≤ n) g).filter
            fun a ↦ ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
              {z₁, z₂}).card ≤ 2 * (n - (k + 2)).factorial := by
      intro g hg z₁ z₂ hz
      have hsub :
          ((fixPrefixSet (by omega : k ≤ n) g).filter
              fun a ↦ ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
                {z₁, z₂}) ⊆
            ((fixPrefixSet (by omega : k ≤ n) g).filter
                fun a ↦ a ⟨2 * t.1, by omega⟩ = z₁ ∧ a ⟨2 * t.1 + 1, by omega⟩ = z₂) ∪
            ((fixPrefixSet (by omega : k ≤ n) g).filter
                fun a ↦ a ⟨2 * t.1, by omega⟩ = z₂ ∧ a ⟨2 * t.1 + 1, by omega⟩ = z₁) := by
        intro a ha
        obtain ⟨hfix, hpair⟩ := Finset.mem_filter.mp ha
        have hmem1 := (Finset.ext_iff.mp hpair (a ⟨2 * t.1, by omega⟩)).mp (by simp)
        have hmem2 := (Finset.ext_iff.mp hpair (a ⟨2 * t.1 + 1, by omega⟩)).mp (by simp)
        have hne_a : a ⟨2 * t.1, by omega⟩ ≠ a ⟨2 * t.1 + 1, by omega⟩ := a.injective.ne huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rw [Finset.mem_union]
        rcases hmem1 with h1' | h1'
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨hfix, h1', hmem2.resolve_left fun e ↦ hne_a (h1'.trans e.symm)⟩)
        · exact Or.inr (Finset.mem_filter.mpr
            ⟨hfix, h1', hmem2.resolve_right fun e ↦ hne_a (h1'.trans e.symm)⟩)
      calc
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (n - (k + 2)).factorial + (n - (k + 2)).factorial :=
          Nat.add_le_add
            (card_fixPrefixSet_pair_ordered hk2 g hg huv
              (by dsimp; omega) (by dsimp; omega) hz)
            (card_fixPrefixSet_pair_ordered hk2 g hg huv
              (by dsimp; omega) (by dsimp; omega) hz.symm)
        _ = 2 * (n - (k + 2)).factorial := by ring
    have hfac_eq :
        ((n - k).choose 2 : ℝ) * (2 * ((n - (k + 2)).factorial : ℝ)) =
          ((n - k).factorial : ℝ) := by
      have hnat : (n - k).choose 2 * (2 * (n - (k + 2)).factorial) = (n - k).factorial := by
        have hf := factorial_eq_two_mul_choose_two (n - k) (by omega)
        rw [show n - k - 2 = n - (k + 2) by omega] at hf
        linarith
      exact_mod_cast hnat
    have hch_pos : (0 : ℝ) < ((n - k).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (show 2 ≤ n - k by omega)
    rw [hprod_eq, Finset.card_product, Nat.cast_mul,
      card_fixPrefixSet (by omega : k ≤ n) ga hga, card_fixPrefixSet (by omega : k ≤ n) gb hgb]
    have hA : (((fixPrefixSet (by omega : k ≤ n) ga).filter
        fun a ↦ ({a ⟨2 * t.1, by omega⟩, a ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
          {x₁, x₂}).card : ℝ) ≤ ((n - k).factorial : ℝ) / ((n - k).choose 2 : ℝ) := by
      rw [le_div_iff₀ hch_pos, mul_comm, ← hfac_eq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpair_le ga hga x₁ x₂ hx) hch_pos.le
    have hB : (((fixPrefixSet (by omega : k ≤ n) gb).filter
        fun b ↦ ({b ⟨2 * t.1, by omega⟩, b ⟨2 * t.1 + 1, by omega⟩} : Finset (Fin n)) =
          {y₁, y₂}).card : ℝ) ≤ ((n - k).factorial : ℝ) / ((n - k).choose 2 : ℝ) := by
      rw [le_div_iff₀ hch_pos, mul_comm, ← hfac_eq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpair_le gb hgb y₁ y₂ hy) hch_pos.le
    calc
      _ ≤ (((n - k).factorial : ℝ) / ((n - k).choose 2 : ℝ)) *
            (((n - k).factorial : ℝ) / ((n - k).choose 2 : ℝ)) :=
        mul_le_mul hA hB (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hch_pos.le)
      _ = ((n - k).factorial : ℝ) * ((n - k).factorial : ℝ) / ((n - k).choose 2 : ℝ) ^ 2 := by
        ring
  have hbiUnion :
      ((fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
          fun p ↦ pairSlot p.1 p.2 t ∈ R) =
        R.biUnion fun τ ↦
          (fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
            fun p ↦ pairSlot p.1 p.2 t = τ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hp, hR⟩ ↦ ⟨_, hR, hp, rfl⟩, fun ⟨_, hR, hp, h⟩ ↦ ⟨hp, h ▸ hR⟩⟩
  rw [hbiUnion]
  calc
    (((R.biUnion fun τ ↦
        (fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
          fun p ↦ pairSlot p.1 p.2 t = τ).card : ℝ))
      ≤ ∑ τ ∈ R,
          (((fixPrefixSet (by omega : k ≤ n) ga ×ˢ fixPrefixSet (by omega : k ≤ n) gb).filter
            fun p ↦ pairSlot p.1 p.2 t = τ).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _τ ∈ R, (((fixPrefixSet (by omega : k ≤ n) ga).card : ℝ) *
          ((fixPrefixSet (by omega : k ≤ n) gb).card : ℝ) / ((Nat.choose (n - k) 2 : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun τ hτ ↦ hsingle τ (hR hτ)
    _ = ((fixPrefixSet (by omega : k ≤ n) ga).card : ℝ) *
          ((fixPrefixSet (by omega : k ≤ n) gb).card : ℝ) *
          ((R.card : ℝ) / ((Nat.choose (n - k) 2 : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end PrefixCounting

end Papers.arxiv_2107_07833
