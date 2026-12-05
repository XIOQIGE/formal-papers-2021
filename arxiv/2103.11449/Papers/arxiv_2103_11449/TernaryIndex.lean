module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Alpay, Paula Cerejeiras, Uwe Kähler,
   "Generalized Grassmann algebras and applications to stochastic processes", arXiv:2103.11449,
   https://arxiv.org/abs/2103.11449, DOI: https://doi.org/10.1002/mma.7781. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fintype.Pi

/-!
# Ternary Multi-Indices and Commutation Cocycle

Combinatorial and root-of-unity foundation for Section 2 (``) and Section 3 of
Daniel Alpay, Paula Cerejeiras, and Uwe Kähler, *Generalized Grassmann algebras and applications
to stochastic processes*, `arXiv:2103.11449`.

## Main declarations

- `Papers.arxiv_2103_11449.omega3`: primitive cube root of unity $\omega = e^{2\pi i / 3}$.
- `Papers.arxiv_2103_11449.TernaryIndex`: ternary multi-indices $\iota \to_0 \{0, 1, 2\}$,
  weights, support cardinalities, bounded addition (`CanAdd`, `addOfCanAdd`), coordinatewise order
  (`Le`, `subOfLe`), binary indices (`IsBinary`, `doubleOfIsBinary`), inversion count `invCount`,
  commutation cocycle `sigma` (`sigma_cocycle`, `sigma_mul_assoc_sum`), and the base-3 encoding
  bijection `TernaryIndex.ternaryIndexNatEquiv : TernaryIndex ℕ ≃ ℕ`.

## Source correspondence

- ``: `omega3`, `omega3_pow_three`, `one_add_omega3_add_sq`
- ``, ``, ``:
  `TernaryIndex`, `TernaryIndex.weight`, `TernaryIndex.supportCard`, `TernaryIndex.sigma`
- Section 3.1 canonical exponential Kondratiev weights: `TernaryIndex.ternaryIndexNatEquiv`,
  `TernaryIndex.ternaryIndexNatEquiv_addOfCanAdd`

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2103_11449

public section

noncomputable section

/-! ### Primitive cube root of unity -/

/-- The primitive third root of unity $\omega = e^{2\pi i / 3}$. -/
def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega3_def : omega3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl
@[simp] theorem omega3_pow_three : omega3 ^ 3 = 1 := by
  rw [omega3_def, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
theorem omega3_ne_zero : omega3 ≠ 0 := by rw [omega3_def]; exact Complex.exp_ne_zero _
theorem omega3_ne_one : omega3 ≠ 1 := by
  rw [omega3_def, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    2 * Real.pi * Complex.I * (1 : ℕ) / (3 : ℕ) by push_cast; ring, ne_eq,
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide)]; decide
theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    rw [show (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 by ring, omega3_pow_three,
      sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega3_ne_one)
@[simp] theorem norm_omega3 : ‖omega3‖ = 1 := by
  rw [omega3_def, show (2 * Real.pi * Complex.I / 3 : ℂ) =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
@[simp] theorem omega3_mul_sq : omega3 * omega3 ^ 2 = 1 := by rw [← pow_succ', omega3_pow_three]
@[simp] theorem omega3_sq_mul : omega3 ^ 2 * omega3 = 1 := by rw [← pow_succ, omega3_pow_three]
theorem omega3_sq_mul_sq : omega3 ^ 2 * omega3 ^ 2 = omega3 := by
  rw [show omega3 ^ 2 * omega3 ^ 2 = (omega3 ^ 2 * omega3) * omega3 by ring,
    omega3_sq_mul, one_mul]
@[simp] theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  have hmul : omega3 * star omega3 = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega3, one_pow,
      Complex.ofReal_one]
  calc star omega3 = (omega3 ^ 2 * omega3) * star omega3 := by rw [omega3_sq_mul, one_mul]
    _ = omega3 ^ 2 * (omega3 * star omega3) := mul_assoc _ _ _
    _ = omega3 ^ 2 := by rw [hmul, mul_one]
@[simp] theorem omega3_pow_three_mul (k : ℕ) : omega3 ^ (3 * k) = 1 := by
  rw [pow_mul, omega3_pow_three, one_pow]
theorem star_omega3_pow (k : ℕ) : star (omega3 ^ k) = omega3 ^ (2 * k) := by
  rw [star_pow, star_omega3, ← pow_mul, mul_comm]
theorem omega3_pow_eq_of_mod_eq {a b : ℕ} (h : a % 3 = b % 3) : omega3 ^ a = omega3 ^ b := by
  have hmod : ∀ n : ℕ, omega3 ^ n = omega3 ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, omega3_pow_three_mul, one_mul]
  rw [hmod a, hmod b, h]

/-! ### Ternary multi-indices -/

/-- Ternary multi-indices $\iota \to_0 \{0, 1, 2\}$ with finite support. -/
@[ext]
structure TernaryIndex (ι : Type*) where
  /-- The underlying finitely supported natural-number function. -/
  toFinsupp : ι →₀ ℕ
  /-- Every entry is at most `2`. -/
  le_two : ∀ i, toFinsupp i ≤ 2

namespace TernaryIndex

variable {ι : Type*}

instance instFunLike : FunLike (TernaryIndex ι) ι ℕ where
  coe ν := ν.toFinsupp
  coe_injective ν μ h := by cases ν; cases μ; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_mk (f : ι →₀ ℕ) (hf : ∀ i, f i ≤ 2) (i : ι) :
    (⟨f, hf⟩ : TernaryIndex ι) i = f i := by rfl
@[simp] theorem toFinsupp_apply (ν : TernaryIndex ι) (i : ι) : ν.toFinsupp i = ν i := by rfl
@[simp] theorem le_two_apply (ν : TernaryIndex ι) (i : ι) : ν i ≤ 2 := ν.le_two i
theorem ext_apply {ν μ : TernaryIndex ι} (h : ∀ i, ν i = μ i) : ν = μ := DFunLike.ext ν μ h
instance instZero : Zero (TernaryIndex ι) where zero := ⟨0, fun _ ↦ Nat.zero_le 2⟩
instance instInhabited : Inhabited (TernaryIndex ι) := ⟨0⟩
@[simp] theorem zero_toFinsupp : (0 : TernaryIndex ι).toFinsupp = 0 := by rfl
@[simp] theorem zero_apply (i : ι) : (0 : TernaryIndex ι) i = 0 := by rfl
instance instDecidableEq [DecidableEq ι] : DecidableEq (TernaryIndex ι) := fun ν μ ↦
  decidable_of_iff (ν.toFinsupp = μ.toFinsupp) ⟨fun h ↦ TernaryIndex.ext h, congrArg toFinsupp⟩

/-- Equivalence between `TernaryIndex ι` and `ι → Fin 3` for finite `ι`. -/
def equivFunFinThree [Fintype ι] : TernaryIndex ι ≃ (ι → Fin 3) where
  toFun ν i := ⟨ν i, Nat.lt_succ_of_le (ν.le_two i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).val), fun i ↦ by
    simpa using Nat.le_of_lt_succ (f i).isLt⟩
  left_inv ν := by ext i; simp
  right_inv f := by ext i; simp

@[simp] theorem equivFunFinThree_apply [Fintype ι] (ν : TernaryIndex ι) (i : ι) :
    (equivFunFinThree ν i).val = ν i := by rfl
instance instFintype [Fintype ι] [DecidableEq ι] : Fintype (TernaryIndex ι) :=
  Fintype.ofEquiv (ι → Fin 3) equivFunFinThree.symm
theorem card_ternaryIndex_fin (d : ℕ) : Fintype.card (TernaryIndex (Fin d)) = 3 ^ d := by
  rw [Fintype.card_congr equivFunFinThree, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Single-coordinate ternary multi-index with value `k ≤ 2` at `i`. -/
def single (i : ι) (k : ℕ) (hk : k ≤ 2) : TernaryIndex ι :=
  ⟨Finsupp.single i k, fun j ↦ by
    classical by_cases h : i = j
    · subst h; simpa using hk
    · simp [h]⟩

@[simp] theorem single_toFinsupp (i : ι) (k : ℕ) (hk : k ≤ 2) :
    (single i k hk).toFinsupp = Finsupp.single i k := by rfl
theorem single_apply [DecidableEq ι] (i j : ι) (k : ℕ) (hk : k ≤ 2) :
    single i k hk j = if i = j then k else 0 := by
  rw [← toFinsupp_apply, single_toFinsupp, Finsupp.single_apply]
@[simp] theorem single_apply_same (i : ι) (k : ℕ) (hk : k ≤ 2) : single i k hk i = k := by
  classical simp [single_apply]
@[simp] theorem single_apply_of_ne {i j : ι} (h : i ≠ j) (k : ℕ) (hk : k ≤ 2) :
    single i k hk j = 0 := by classical simp [single_apply, h]
@[simp] theorem single_zero (i : ι) (hk : 0 ≤ 2 := by decide) : single i 0 hk = 0 := by
  ext j; simp [single_toFinsupp]

/-- Basis generator multi-index with `1` at `i`. -/
def gen (i : ι) : TernaryIndex ι := single i 1 (by decide)
/-- Squared basis generator multi-index with `2` at `i`. -/
def genSq (i : ι) : TernaryIndex ι := single i 2 (by decide)

theorem gen_def (i : ι) : gen i = single i 1 (by decide) := by rfl
theorem genSq_def (i : ι) : genSq i = single i 2 (by decide) := by rfl
theorem gen_apply [DecidableEq ι] (i j : ι) : gen i j = if i = j then 1 else 0 := by
  rw [gen_def, single_apply]
@[simp] theorem gen_apply_same (i : ι) : gen i i = 1 := by rw [gen_def, single_apply_same]
@[simp] theorem gen_apply_of_ne {i j : ι} (h : i ≠ j) : gen i j = 0 := by
  rw [gen_def, single_apply_of_ne h]
theorem genSq_apply [DecidableEq ι] (i j : ι) : genSq i j = if i = j then 2 else 0 := by
  rw [genSq_def, single_apply]
@[simp] theorem genSq_apply_same (i : ι) : genSq i i = 2 := by rw [genSq_def, single_apply_same]
@[simp] theorem genSq_apply_of_ne {i j : ι} (h : i ≠ j) : genSq i j = 0 := by
  rw [genSq_def, single_apply_of_ne h]
@[simp] theorem gen_ne_zero (i : ι) : gen i ≠ 0 := fun h ↦ by
  have := DFunLike.congr_fun h i; simp at this
@[simp] theorem genSq_ne_zero (i : ι) : genSq i ≠ 0 := fun h ↦ by
  have := DFunLike.congr_fun h i; simp at this
@[simp] theorem gen_inj {i j : ι} : gen i = gen j ↔ i = j := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hi := DFunLike.congr_fun h i; rw [gen_apply_same] at hi
  by_contra hne; rw [gen_apply_of_ne (Ne.symm hne)] at hi; exact one_ne_zero hi
@[simp] theorem genSq_inj {i j : ι} : genSq i = genSq j ↔ i = j := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hi := DFunLike.congr_fun h i; rw [genSq_apply_same] at hi
  by_contra hne; rw [genSq_apply_of_ne (Ne.symm hne)] at hi; omega

/-- Total degree (weight) `|ν| = ∑ i, ν i` of a ternary multi-index. -/
def weight (ν : TernaryIndex ι) : ℕ := ν.toFinsupp.sum fun _ k ↦ k

theorem weight_def (ν : TernaryIndex ι) : weight ν = ν.toFinsupp.sum fun _ k ↦ k := by rfl
@[simp] theorem weight_zero : weight (0 : TernaryIndex ι) = 0 := by simp [weight_def]
@[simp] theorem weight_single (i : ι) (k : ℕ) (hk : k ≤ 2) : weight (single i k hk) = k := by
  classical simp [weight_def]
@[simp] theorem weight_gen (i : ι) : weight (gen i) = 1 := by rw [gen_def, weight_single]
@[simp] theorem weight_genSq (i : ι) : weight (genSq i) = 2 := by rw [genSq_def, weight_single]
@[simp] theorem weight_eq_zero_iff {ν : TernaryIndex ι} : ν.weight = 0 ↔ ν = 0 := by
  rw [weight_def, Finsupp.sum, Finset.sum_eq_zero_iff, TernaryIndex.ext_iff, zero_toFinsupp,
    Finsupp.ext_iff]
  simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.coe_zero, Pi.zero_apply]
  exact ⟨fun h i ↦ by_contra fun hi ↦ hi (h i hi), fun h i _ ↦ h i⟩
theorem weight_fin {d : ℕ} (ν : TernaryIndex (Fin d)) : ν.weight = ∑ i : Fin d, ν i := by
  rw [weight_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp
theorem weight_le_two_mul_fin {d : ℕ} (ν : TernaryIndex (Fin d)) : ν.weight ≤ 2 * d := by
  rw [weight_fin]
  calc ∑ i : Fin d, ν i ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ ↦ ν.le_two i
    _ = 2 * d := by simp [mul_comm]

/-- Number of nonzero coordinates `#ν` of a ternary multi-index. -/
def supportCard (ν : TernaryIndex ι) : ℕ := ν.toFinsupp.support.card

theorem supportCard_def (ν : TernaryIndex ι) :
    supportCard ν = ν.toFinsupp.support.card := by rfl
@[simp] theorem supportCard_zero : supportCard (0 : TernaryIndex ι) = 0 := by
  simp [supportCard_def]
@[simp] theorem supportCard_eq_zero_iff {ν : TernaryIndex ι} : ν.supportCard = 0 ↔ ν = 0 := by
  simp [supportCard_def, TernaryIndex.ext_iff]
@[simp] theorem supportCard_gen (i : ι) : supportCard (gen i) = 1 := by
  simp [supportCard_def, gen_def]
@[simp] theorem supportCard_genSq (i : ι) : supportCard (genSq i) = 1 := by
  simp [supportCard_def, genSq_def]

/-- Two ternary multi-indices can be added iff every coordinate sum is at most `2`. -/
def CanAdd (ν μ : TernaryIndex ι) : Prop := ∀ i, ν i + μ i ≤ 2
theorem canAdd_iff (ν μ : TernaryIndex ι) : CanAdd ν μ ↔ ∀ i, ν i + μ i ≤ 2 := by rfl

theorem canAdd_iff_mem_support (ν μ : TernaryIndex ι) :
    CanAdd ν μ ↔ ∀ i ∈ ν.toFinsupp.support, ν i + μ i ≤ 2 := by
  rw [canAdd_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ ν.toFinsupp.support
  · exact h i hi
  · have h0 : ν i = 0 := Finsupp.notMem_support_iff.mp hi
    rw [h0, zero_add]; exact μ.le_two i

instance instDecidableCanAdd (ν μ : TernaryIndex ι) : Decidable (CanAdd ν μ) :=
  decidable_of_iff (∀ i ∈ ν.toFinsupp.support, ν i + μ i ≤ 2) (canAdd_iff_mem_support ν μ).symm

/-- Pointwise sum of two ternary multi-indices satisfying `CanAdd ν μ`. -/
def addOfCanAdd {ν μ : TernaryIndex ι} (h : CanAdd ν μ) : TernaryIndex ι :=
  ⟨ν.toFinsupp + μ.toFinsupp, fun i ↦ (canAdd_iff ν μ).mp h i⟩

@[simp] theorem addOfCanAdd_toFinsupp {ν μ : TernaryIndex ι} (h : CanAdd ν μ) :
    (addOfCanAdd h).toFinsupp = ν.toFinsupp + μ.toFinsupp := by rfl
@[simp] theorem addOfCanAdd_apply {ν μ : TernaryIndex ι} (h : CanAdd ν μ) (i : ι) :
    addOfCanAdd h i = ν i + μ i := by
  rw [← toFinsupp_apply, addOfCanAdd_toFinsupp, Finsupp.coe_add, Pi.add_apply]; rfl
@[simp] theorem weight_addOfCanAdd {ν μ : TernaryIndex ι} (h : CanAdd ν μ) :
    (addOfCanAdd h).weight = ν.weight + μ.weight := by
  simp only [weight_def, addOfCanAdd_toFinsupp]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
@[simp] theorem canAdd_zero_left (ν : TernaryIndex ι) : CanAdd 0 ν := by
  rw [canAdd_iff]; intro i; rw [zero_apply, zero_add]; exact ν.le_two i
@[simp] theorem canAdd_zero_right (ν : TernaryIndex ι) : CanAdd ν 0 := by
  rw [canAdd_iff]; intro i; rw [zero_apply, add_zero]; exact ν.le_two i
theorem canAdd_comm {ν μ : TernaryIndex ι} : CanAdd ν μ ↔ CanAdd μ ν := by
  simp [canAdd_iff, add_comm]
@[simp] theorem addOfCanAdd_zero_left (ν : TernaryIndex ι) :
    addOfCanAdd (canAdd_zero_left ν) = ν := by ext i; simp
@[simp] theorem addOfCanAdd_zero_right (ν : TernaryIndex ι) :
    addOfCanAdd (canAdd_zero_right ν) = ν := by ext i; simp
theorem addOfCanAdd_comm {ν μ : TernaryIndex ι} (h : CanAdd ν μ) :
    addOfCanAdd h = addOfCanAdd (canAdd_comm.mp h) := by ext i; simp [add_comm]
@[simp] theorem canAdd_gen_self (i : ι) : CanAdd (gen i) (gen i) := by
  rw [canAdd_iff]; intro j; by_cases h : i = j <;> simp [h]
@[simp] theorem addOfCanAdd_gen_self (i : ι) : addOfCanAdd (canAdd_gen_self i) = genSq i := by
  ext j; by_cases h : i = j <;> simp [h]

theorem canAdd_single_single_of_ne {i j : ι} (h : i ≠ j) {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) :
    CanAdd (single i a ha) (single j b hb) := by
  rw [canAdd_iff]; intro k
  by_cases hi : i = k <;> by_cases hj : j = k
  · exact (h (hi.trans hj.symm)).elim
  · subst hi; simpa [hj] using ha
  · subst hj; simpa [hi] using hb
  · simp [hi, hj]

theorem canAdd_gen_gen_of_ne {i j : ι} (h : i ≠ j) : CanAdd (gen i) (gen j) :=
  canAdd_single_single_of_ne h (by decide) (by decide)
theorem canAdd_genSq_gen_of_ne {i j : ι} (h : i ≠ j) : CanAdd (genSq i) (gen j) :=
  canAdd_single_single_of_ne h (by decide) (by decide)
theorem canAdd_gen_genSq_of_ne {i j : ι} (h : i ≠ j) : CanAdd (gen i) (genSq j) :=
  canAdd_single_single_of_ne h (by decide) (by decide)
theorem canAdd_genSq_genSq_of_ne {i j : ι} (h : i ≠ j) : CanAdd (genSq i) (genSq j) :=
  canAdd_single_single_of_ne h (by decide) (by decide)
theorem not_canAdd_gen_genSq_self (i : ι) : ¬ CanAdd (gen i) (genSq i) := fun h ↦ by
  have := (canAdd_iff _ _).mp h i; simp at this
theorem not_canAdd_genSq_self (i : ι) : ¬ CanAdd (genSq i) (genSq i) := fun h ↦ by
  have := (canAdd_iff _ _).mp h i; simp at this

/-- Coordinatewise order on ternary multi-indices. -/
def Le (ν μ : TernaryIndex ι) : Prop := ∀ i, ν i ≤ μ i
theorem le_iff (ν μ : TernaryIndex ι) : Le ν μ ↔ ∀ i, ν i ≤ μ i := by rfl

theorem le_iff_mem_support (ν μ : TernaryIndex ι) :
    Le ν μ ↔ ∀ i ∈ ν.toFinsupp.support, ν i ≤ μ i := by
  rw [le_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ ν.toFinsupp.support
  · exact h i hi
  · rw [show ν i = 0 from Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

instance instDecidableLe (ν μ : TernaryIndex ι) : Decidable (Le ν μ) :=
  decidable_of_iff (∀ i ∈ ν.toFinsupp.support, ν i ≤ μ i) (le_iff_mem_support ν μ).symm

/-- Pointwise difference `μ - ν` when `Le ν μ`. -/
def subOfLe {ν μ : TernaryIndex ι} (_h : Le ν μ) : TernaryIndex ι :=
  ⟨Finsupp.zipWith (· - ·) rfl μ.toFinsupp ν.toFinsupp, fun i ↦
    (Nat.sub_le _ _).trans (μ.le_two i)⟩

@[simp] theorem subOfLe_apply {ν μ : TernaryIndex ι} (h : Le ν μ) (i : ι) :
    subOfLe h i = μ i - ν i := by rw [← toFinsupp_apply]; rfl
theorem canAdd_subOfLe {ν μ : TernaryIndex ι} (h : Le ν μ) : CanAdd ν (subOfLe h) := by
  rw [canAdd_iff]; intro i; rw [subOfLe_apply, Nat.add_sub_cancel' ((le_iff ν μ).mp h i)]
  exact μ.le_two i
@[simp] theorem addOfCanAdd_subOfLe {ν μ : TernaryIndex ι} (h : Le ν μ) :
    addOfCanAdd (canAdd_subOfLe h) = μ := by
  ext i; simp [Nat.add_sub_cancel' ((le_iff ν μ).mp h i)]

/-- Predicate asserting that all entries of `ν` lie in `{0, 1}`. -/
def IsBinary (ν : TernaryIndex ι) : Prop := ∀ i, ν i ≤ 1
theorem isBinary_iff (ν : TernaryIndex ι) : IsBinary ν ↔ ∀ i, ν i ≤ 1 := by rfl

theorem isBinary_iff_mem_support (ν : TernaryIndex ι) :
    IsBinary ν ↔ ∀ i ∈ ν.toFinsupp.support, ν i ≤ 1 := by
  rw [isBinary_iff]; refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ ν.toFinsupp.support
  · exact h i hi
  · rw [show ν i = 0 from Finsupp.notMem_support_iff.mp hi]; decide

instance instDecidableIsBinary (ν : TernaryIndex ι) : Decidable (IsBinary ν) :=
  decidable_of_iff (∀ i ∈ ν.toFinsupp.support, ν i ≤ 1) (isBinary_iff_mem_support ν).symm

/-- Doubling `2 • ν` of a binary multi-index. -/
def doubleOfIsBinary {ν : TernaryIndex ι} (h : IsBinary ν) : TernaryIndex ι :=
  ⟨2 • ν.toFinsupp, fun i ↦ by
    simpa [toFinsupp_apply] using Nat.mul_le_mul_left 2 ((isBinary_iff ν).mp h i)⟩

@[simp] theorem doubleOfIsBinary_toFinsupp {ν : TernaryIndex ι} (h : IsBinary ν) :
    (doubleOfIsBinary h).toFinsupp = 2 • ν.toFinsupp := by rfl
@[simp] theorem doubleOfIsBinary_apply {ν : TernaryIndex ι} (h : IsBinary ν) (i : ι) :
    doubleOfIsBinary h i = 2 * ν i := by
  rw [← toFinsupp_apply, doubleOfIsBinary_toFinsupp, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, toFinsupp_apply]
@[simp] theorem isBinary_zero : IsBinary (0 : TernaryIndex ι) := by
  rw [isBinary_iff]; intro _; simp
@[simp] theorem doubleOfIsBinary_zero : doubleOfIsBinary (isBinary_zero (ι := ι)) = 0 := by
  ext i; simp
@[simp] theorem isBinary_gen (i : ι) : IsBinary (gen i) := by
  rw [isBinary_iff]; intro j; by_cases h : i = j <;> simp [h]
@[simp] theorem doubleOfIsBinary_gen (i : ι) : doubleOfIsBinary (isBinary_gen i) = genSq i := by
  ext j; by_cases h : i = j <;> simp [h]
@[simp] theorem not_isBinary_genSq (i : ι) : ¬ IsBinary (genSq i) := fun h ↦ by
  have := (isBinary_iff _).mp h i; simp at this
theorem canAdd_self_of_isBinary {ν : TernaryIndex ι} (h : IsBinary ν) : CanAdd ν ν := by
  rw [canAdd_iff]; intro i; have := (isBinary_iff ν).mp h i; omega

theorem not_isBinary_doubleOfIsBinary_of_ne_zero {ν : TernaryIndex ι} (h : IsBinary ν)
    (hne : ν ≠ 0) : ¬ IsBinary (doubleOfIsBinary h) := fun hd ↦ by
  apply hne; ext i; have h1 := (isBinary_iff _).mp hd i; rw [doubleOfIsBinary_apply] at h1
  simp; omega

theorem canAdd_doubleOfIsBinary {ν μ : TernaryIndex ι}
    (hν : IsBinary ν) (hμ : IsBinary μ) (hsum : CanAdd ν μ) (hbin : IsBinary (addOfCanAdd hsum)) :
    CanAdd (doubleOfIsBinary hμ) (doubleOfIsBinary hν) := by
  rw [canAdd_iff]; intro i; simp only [doubleOfIsBinary_apply]
  have hi := (isBinary_iff _).mp hbin i; rw [addOfCanAdd_apply] at hi; omega

/-- Inversion count `∑_{s < j} ν_j * μ_s` governing commutation signs in `TernaryGrassmann`. -/
def invCount [LinearOrder ι] (ν μ : TernaryIndex ι) : ℕ :=
  ν.toFinsupp.sum fun j vj ↦ μ.toFinsupp.sum fun s ms ↦ if s < j then vj * ms else 0

theorem invCount_def [LinearOrder ι] (ν μ : TernaryIndex ι) :
    invCount ν μ = ν.toFinsupp.sum fun j vj ↦
      μ.toFinsupp.sum fun s ms ↦ if s < j then vj * ms else 0 := by rfl
@[simp] theorem invCount_zero_left [LinearOrder ι] (μ : TernaryIndex ι) : invCount 0 μ = 0 := by
  simp [invCount_def]
@[simp] theorem invCount_zero_right [LinearOrder ι] (ν : TernaryIndex ι) : invCount ν 0 = 0 := by
  simp [invCount_def]

theorem invCount_addOfCanAdd_left [LinearOrder ι] {ν₁ ν₂ : TernaryIndex ι}
    (h : CanAdd ν₁ ν₂) (μ : TernaryIndex ι) :
    invCount (addOfCanAdd h) μ = invCount ν₁ μ + invCount ν₂ μ := by
  simp only [invCount_def, addOfCanAdd_toFinsupp]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j a b ↦ ?_)
  rw [← Finsupp.sum_add]; congr 1; ext s ms; split_ifs <;> ring

theorem invCount_addOfCanAdd_right [LinearOrder ι] (ν : TernaryIndex ι) {μ₁ μ₂ : TernaryIndex ι}
    (h : CanAdd μ₁ μ₂) :
    invCount ν (addOfCanAdd h) = invCount ν μ₁ + invCount ν μ₂ := by
  simp only [invCount_def, addOfCanAdd_toFinsupp]
  rw [← Finsupp.sum_add]; congr 1; ext j vj
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun s a b ↦ ?_)
  split_ifs <;> ring

theorem invCount_doubleOfIsBinary_left [LinearOrder ι] {ν : TernaryIndex ι} (h : IsBinary ν)
    (μ : TernaryIndex ι) : invCount (doubleOfIsBinary h) μ = 2 * invCount ν μ := by
  rw [show doubleOfIsBinary h = addOfCanAdd (canAdd_self_of_isBinary h) by ext i; simp; omega,
    invCount_addOfCanAdd_left, two_mul]

theorem invCount_doubleOfIsBinary_right [LinearOrder ι] (ν : TernaryIndex ι)
    {μ : TernaryIndex ι} (h : IsBinary μ) :
    invCount ν (doubleOfIsBinary h) = 2 * invCount ν μ := by
  rw [show doubleOfIsBinary h = addOfCanAdd (canAdd_self_of_isBinary h) by ext i; simp; omega,
    invCount_addOfCanAdd_right, two_mul]

theorem invCount_single_single [LinearOrder ι] {i j : ι} (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    invCount (single i a ha) (single j b hb) = if j < i then a * b else 0 := by
  classical simp only [invCount_def, single_toFinsupp]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

/-- Commutation phase `σ(ν, μ) = ω^{2 · invCount ν μ}` when `CanAdd ν μ`, and `0` otherwise. -/
def sigma [LinearOrder ι] (ν μ : TernaryIndex ι) : ℂ :=
  if CanAdd ν μ then omega3 ^ (2 * invCount ν μ) else 0

theorem sigma_def [LinearOrder ι] (ν μ : TernaryIndex ι) :
    sigma ν μ = if CanAdd ν μ then omega3 ^ (2 * invCount ν μ) else 0 := by rfl
@[simp] theorem sigma_zero_left [LinearOrder ι] (μ : TernaryIndex ι) : sigma 0 μ = 1 := by
  simp [sigma_def]
@[simp] theorem sigma_zero_right [LinearOrder ι] (ν : TernaryIndex ι) : sigma ν 0 = 1 := by
  simp [sigma_def]
theorem sigma_of_not_canAdd [LinearOrder ι] {ν μ : TernaryIndex ι} (h : ¬ CanAdd ν μ) :
    sigma ν μ = 0 := by simp [sigma_def, h]
theorem sigma_of_canAdd [LinearOrder ι] {ν μ : TernaryIndex ι} (h : CanAdd ν μ) :
    sigma ν μ = omega3 ^ (2 * invCount ν μ) := by simp [sigma_def, h]
theorem norm_sigma_le_one [LinearOrder ι] (ν μ : TernaryIndex ι) : ‖sigma ν μ‖ ≤ 1 := by
  rw [sigma_def]; split_ifs <;> simp
theorem norm_sigma_of_canAdd [LinearOrder ι] {ν μ : TernaryIndex ι} (h : CanAdd ν μ) :
    ‖sigma ν μ‖ = 1 := by rw [sigma_of_canAdd h, norm_pow, norm_omega3, one_pow]
@[simp] theorem sigma_gen_gen_lt [LinearOrder ι] {i j : ι} (h : i < j) :
    sigma (gen i) (gen j) = 1 := by
  rw [sigma_of_canAdd (canAdd_gen_gen_of_ne (ne_of_lt h)), gen_def, gen_def,
    invCount_single_single]; simp [not_lt_of_gt h]
@[simp] theorem sigma_gen_gen_gt [LinearOrder ι] {i j : ι} (h : i < j) :
    sigma (gen j) (gen i) = omega3 ^ 2 := by
  rw [sigma_of_canAdd (canAdd_gen_gen_of_ne (ne_of_gt h)), gen_def, gen_def,
    invCount_single_single]; simp [h]
@[simp] theorem sigma_gen_gen_self [LinearOrder ι] (i : ι) : sigma (gen i) (gen i) = 1 := by
  rw [sigma_of_canAdd (canAdd_gen_self i), gen_def, invCount_single_single]; simp

theorem sigma_cocycle [LinearOrder ι] {ν μ η : TernaryIndex ι}
    (h₁ : CanAdd ν μ) (h₂ : CanAdd (addOfCanAdd h₁) η) :
    ∃ (h₃ : CanAdd μ η) (h₄ : CanAdd ν (addOfCanAdd h₃)),
      addOfCanAdd h₂ = addOfCanAdd h₄ ∧
      sigma ν μ * sigma (addOfCanAdd h₁) η = sigma μ η * sigma ν (addOfCanAdd h₃) := by
  have h₃ : CanAdd μ η := fun i ↦ by have := (canAdd_iff _ _).mp h₂ i; simp at this; omega
  have h₄ : CanAdd ν (addOfCanAdd h₃) := fun i ↦ by
    have := (canAdd_iff _ _).mp h₂ i; simp at this ⊢; omega
  refine ⟨h₃, h₄, by ext i; simp [add_assoc], ?_⟩
  rw [sigma_of_canAdd h₁, sigma_of_canAdd h₂, sigma_of_canAdd h₃, sigma_of_canAdd h₄,
    ← pow_add, ← pow_add, invCount_addOfCanAdd_left, invCount_addOfCanAdd_right]; congr 1; ring

theorem sigma_mul_assoc_sum [LinearOrder ι] (ν μ η γ : TernaryIndex ι) :
    (if h₁ : CanAdd ν μ then
      if h₂ : CanAdd (addOfCanAdd h₁) η then
        if addOfCanAdd h₂ = γ then sigma ν μ * sigma (addOfCanAdd h₁) η else 0
      else 0 else 0) =
    (if h₁ : CanAdd μ η then
      if h₂ : CanAdd ν (addOfCanAdd h₁) then
        if addOfCanAdd h₂ = γ then sigma μ η * sigma ν (addOfCanAdd h₁) else 0
      else 0 else 0) := by
  by_cases h123 : ∀ i, ν i + μ i + η i ≤ 2
  · have h₁ : CanAdd ν μ := fun i ↦ by have := h123 i; omega
    have h₂ : CanAdd (addOfCanAdd h₁) η := fun i ↦ by simpa using h123 i
    obtain ⟨h₃, h₄, heq, hsig⟩ := sigma_cocycle h₁ h₂
    simp only [h₁, h₂, h₃, h₄, ↓reduceDIte, heq, hsig]
  · trans (0 : ℂ)
    · split_ifs with h₁ h₂
      · exfalso; exact h123 fun i ↦ by simpa using (canAdd_iff _ _).mp h₂ i
      all_goals rfl
    · symm; split_ifs with h₃ h₄
      · exfalso; exact h123 fun i ↦ by have := (canAdd_iff _ _).mp h₄ i; simp at this; omega
      all_goals rfl

/-! ### Base-3 bijection `TernaryIndex ℕ ≃ ℕ` -/

private theorem sum_range_pow_three_div_mod (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 2) (N : ℕ) :
    (∀ k < N, (∑ j ∈ Finset.range N, 3 ^ j * f j) / 3 ^ k % 3 = f k) ∧
    (∀ k ≥ N, (∑ j ∈ Finset.range N, 3 ^ j * f j) / 3 ^ k = 0) := by
  induction N generalizing f with
  | zero => exact ⟨fun _ hk ↦ by omega, fun _ _ ↦ by simp⟩
  | succ N ih =>
    have hS : ∑ j ∈ Finset.range (N + 1), 3 ^ j * f j =
        3 * (∑ j ∈ Finset.range N, 3 ^ j * f (j + 1)) + f 0 := by
      rw [Finset.sum_range_succ', pow_zero, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_assoc]
    have hf0 : f 0 < 3 := Nat.lt_succ_of_le (hf 0)
    have ih' := ih (fun j ↦ f (j + 1)) (fun j ↦ hf (j + 1))
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases k with _ | k
      · rw [pow_zero, Nat.div_one, hS]; omega
      · rw [pow_succ', ← Nat.div_div_eq_div_mul, hS,
          show (3 * (∑ j ∈ Finset.range N, 3 ^ j * f (j + 1)) + f 0) / 3 =
            ∑ j ∈ Finset.range N, 3 ^ j * f (j + 1) by omega]
        exact ih'.1 k (Nat.lt_of_succ_lt_succ hk)
    · rcases k with _ | k
      · omega
      · rw [pow_succ', ← Nat.div_div_eq_div_mul, hS,
          show (3 * (∑ j ∈ Finset.range N, 3 ^ j * f (j + 1)) + f 0) / 3 =
            ∑ j ∈ Finset.range N, 3 ^ j * f (j + 1) by omega]
        exact ih'.2 k (Nat.le_of_succ_le_succ hk)

private theorem sum_range_pow_three_digits (N : ℕ) :
    ∀ n < 3 ^ N, ∑ k ∈ Finset.range N, 3 ^ k * ((n / 3 ^ k) % 3) = n := by
  induction N with
  | zero =>
    intro n hn; simp only [pow_zero] at hn
    have : n = 0 := by omega
    simp [this]
  | succ N ih =>
    intro n hn
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.div_one]
    have hq : n / 3 < 3 ^ N := by rw [pow_succ'] at hn; omega
    have hsum : ∑ k ∈ Finset.range N, 3 ^ (k + 1) * ((n / 3 ^ (k + 1)) % 3) = 3 * (n / 3) := by
      calc ∑ k ∈ Finset.range N, 3 ^ (k + 1) * ((n / 3 ^ (k + 1)) % 3)
          = 3 * ∑ k ∈ Finset.range N, 3 ^ k * (((n / 3) / 3 ^ k) % 3) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_succ', mul_assoc, Nat.div_div_eq_div_mul]
        _ = 3 * (n / 3) := by rw [ih (n / 3) hq]
    rw [hsum]; exact Nat.div_add_mod n 3

private def ofNat (n : ℕ) : TernaryIndex ℕ :=
  ⟨Finsupp.onFinset (Finset.range n) (fun k ↦ (n / 3 ^ k) % 3) (fun k hk ↦ by
    rw [Finset.mem_range]; by_contra hge
    have hlt : n < 3 ^ k :=
      lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
        (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_lt hge))
    exact hk (by rw [Nat.div_eq_of_lt hlt, Nat.zero_mod])),
   fun k ↦ by
     simp only [Finsupp.onFinset_apply]
     exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 3))⟩

private theorem ofNat_apply (n k : ℕ) : ofNat n k = (n / 3 ^ k) % 3 := by
  simp [ofNat, ← toFinsupp_apply]

/-- Base-3 encoding bijection `TernaryIndex ℕ ≃ ℕ` sending `ν` to `∑ k, 3 ^ k * ν k`. -/
def ternaryIndexNatEquiv : TernaryIndex ℕ ≃ ℕ where
  toFun ν := ν.toFinsupp.sum fun k v ↦ 3 ^ k * v
  invFun := ofNat
  left_inv ν := by
    let N := ν.toFinsupp.support.sup id + 1
    have hsub : ν.toFinsupp.support ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hsum : (ν.toFinsupp.sum fun k v ↦ 3 ^ k * v) =
        ∑ k ∈ Finset.range N, 3 ^ k * ν k := by
      rw [Finsupp.sum, ← Finset.sum_subset hsub]
      · rfl
      · intro k _ hkn
        have h0 : ν k = 0 := Finsupp.notMem_support_iff.mp hkn
        rw [h0, mul_zero]
    have hdm := sum_range_pow_three_div_mod (fun k ↦ ν k) (fun k ↦ ν.le_two k) N
    ext k; rw [toFinsupp_apply, toFinsupp_apply]; dsimp only; rw [ofNat_apply, hsum]
    by_cases hk : k < N
    · exact hdm.1 k hk
    · rw [hdm.2 k (Nat.le_of_not_lt hk), Nat.zero_mod]
      have hkn : k ∉ ν.toFinsupp.support := fun hm ↦ hk (Finset.mem_range.mp (hsub hm))
      exact (Finsupp.notMem_support_iff.mp hkn).symm
  right_inv n := by
    have hsub : (ofNat n).toFinsupp.support ⊆ Finset.range n := fun k hk ↦ by
      have hne : (n / 3 ^ k) % 3 ≠ 0 := by
        simpa [ofNat_apply] using Finsupp.mem_support_iff.mp hk
      rw [Finset.mem_range]; by_contra hge
      have hlt : n < 3 ^ k :=
        lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 3))
          (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_of_not_lt hge))
      exact hne (by rw [Nat.div_eq_of_lt hlt, Nat.zero_mod])
    dsimp only; rw [Finsupp.sum, Finset.sum_subset hsub]
    · simpa [toFinsupp_apply, ofNat_apply] using
        sum_range_pow_three_digits n n (Nat.lt_pow_self (by decide : 1 < 3))
    · intro k _ hkn
      have h0 : (ofNat n).toFinsupp k = 0 := Finsupp.notMem_support_iff.mp hkn
      rw [h0, mul_zero]

theorem ternaryIndexNatEquiv_apply (ν : TernaryIndex ℕ) :
    ternaryIndexNatEquiv ν = ν.toFinsupp.sum fun k v ↦ 3 ^ k * v := by rfl

theorem ternaryIndexNatEquiv_symm_apply (n k : ℕ) :
    ternaryIndexNatEquiv.symm n k = (n / 3 ^ k) % 3 := ofNat_apply n k

@[simp] theorem ternaryIndexNatEquiv_zero : ternaryIndexNatEquiv 0 = 0 := by
  simp [ternaryIndexNatEquiv_apply]

@[simp] theorem ternaryIndexNatEquiv_single (k v : ℕ) (hv : v ≤ 2) :
    ternaryIndexNatEquiv (single k v hv) = 3 ^ k * v := by
  simp [ternaryIndexNatEquiv_apply]

@[simp] theorem ternaryIndexNatEquiv_gen (k : ℕ) :
    ternaryIndexNatEquiv (gen k) = 3 ^ k := by
  simp [gen_def]

@[simp] theorem ternaryIndexNatEquiv_genSq (k : ℕ) :
    ternaryIndexNatEquiv (genSq k) = 2 * 3 ^ k := by
  rw [genSq_def, ternaryIndexNatEquiv_single, mul_comm]

@[simp] theorem ternaryIndexNatEquiv_addOfCanAdd {ν μ : TernaryIndex ℕ} (h : CanAdd ν μ) :
    ternaryIndexNatEquiv (addOfCanAdd h) =
      ternaryIndexNatEquiv ν + ternaryIndexNatEquiv μ := by
  simp only [ternaryIndexNatEquiv_apply, addOfCanAdd_toFinsupp]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

@[simp] theorem ternaryIndexNatEquiv_eq_zero_iff {ν : TernaryIndex ℕ} :
    ternaryIndexNatEquiv ν = 0 ↔ ν = 0 := by
  rw [← ternaryIndexNatEquiv_zero, Equiv.apply_eq_iff_eq]

theorem weight_le_ternaryIndexNatEquiv (ν : TernaryIndex ℕ) :
    ν.weight ≤ ternaryIndexNatEquiv ν := by
  rw [weight_def, ternaryIndexNatEquiv_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 3))

end TernaryIndex
end
end
end Papers.arxiv_2103_11449
