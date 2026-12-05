module

public import PaperLib.LinearAlgebra.Matrix.NoncommDet
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Foundational Definitions for the Pre-Pieri Rules

This module introduces the foundational definitions and elementary lemmas from Sections 1, 2.2,
and 4.2 of Darij Grinberg, *The pre-Pieri rules* (`arXiv:2110.03108`), together with the
noncommutative pre-Pieri determinantal families and shift tuples used throughout the paper.

## Main declarations

1. **Tuple weight**: `Papers.arxiv_2110_03108.tupleSum`,
   `Papers.arxiv_2110_03108.tupleSum_def`, `Papers.arxiv_2110_03108.tupleSum_zero`,
   `Papers.arxiv_2110_03108.tupleSum_add`, `Papers.arxiv_2110_03108.tupleSum_sub`,
   `Papers.arxiv_2110_03108.tupleSum_natCast`.
2. **Right `Sₙ`-action on `ℤⁿ`**: `Papers.arxiv_2110_03108.permAct`,
   `Papers.arxiv_2110_03108.permAct_def`, `Papers.arxiv_2110_03108.permAct_apply`,
   `Papers.arxiv_2110_03108.permAct_one`, `Papers.arxiv_2110_03108.permAct_mul`,
   `Papers.arxiv_2110_03108.tupleSum_permAct`,
   `Papers.arxiv_2110_03108.permAct_ne_of_injective`,
   `Papers.arxiv_2110_03108.permAct_eq_iff_of_injective`.
3. **Iverson bracket**: `Papers.arxiv_2110_03108.iverson`,
   `Papers.arxiv_2110_03108.iverson_def`, `Papers.arxiv_2110_03108.iverson_true`,
   `Papers.arxiv_2110_03108.iverson_false`, `Papers.arxiv_2110_03108.iverson_eq_one_iff`,
   `Papers.arxiv_2110_03108.iverson_eq_zero_iff`, `Papers.arxiv_2110_03108.iverson_congr`,
   `Papers.arxiv_2110_03108.prod_iverson_eq_iverson_forall`,
   `Papers.arxiv_2110_03108.iverson_ge_eq_ge_add_one`.
4. **Covering relation**: `Papers.arxiv_2110_03108.covers01`,
   `Papers.arxiv_2110_03108.decidableCovers01`, `Papers.arxiv_2110_03108.covers01_def`,
   `Papers.arxiv_2110_03108.covers01_iff`,
   `Papers.arxiv_2110_03108.covers01_iff_mem_pair`, `Papers.arxiv_2110_03108.covers01_self`,
   `Papers.arxiv_2110_03108.covers01_add_one`.
5. **Permutation tuple**: `Papers.arxiv_2110_03108.permTuple`,
   `Papers.arxiv_2110_03108.permTuple_def`, `Papers.arxiv_2110_03108.permTuple_apply`,
   `Papers.arxiv_2110_03108.tupleSum_permTuple`.
6. **Summation domains for `ℕⁿ` and `{0, 1}ⁿ`**: `Papers.arxiv_2110_03108.natTupleSum`,
   `Papers.arxiv_2110_03108.natTupleSum_def`, `Papers.arxiv_2110_03108.mem_natTupleSum_iff`,
   `Papers.arxiv_2110_03108.intTupleNatSum`, `Papers.arxiv_2110_03108.intTupleNatSum_def`,
   `Papers.arxiv_2110_03108.intTupleNatSum_of_neg`,
   `Papers.arxiv_2110_03108.intTupleNatSum_of_nonneg`,
   `Papers.arxiv_2110_03108.mem_intTupleNatSum_iff`,
   `Papers.arxiv_2110_03108.sum_intTupleNatSum_ofNat`,
   `Papers.arxiv_2110_03108.zeroOneTupleSum`, `Papers.arxiv_2110_03108.zeroOneTupleSum_def`,
   `Papers.arxiv_2110_03108.mem_zeroOneTupleSum_iff`.
7. **Pre-Pieri determinants and shift tuples**: `Papers.arxiv_2110_03108.prePieriMatrix`,
   `Papers.arxiv_2110_03108.prePieriMatrix_def`,
   `Papers.arxiv_2110_03108.prePieriMatrix_apply`, `Papers.arxiv_2110_03108.prePieriT`,
   `Papers.arxiv_2110_03108.prePieriT_def`, `Papers.arxiv_2110_03108.prePieriT_eq_det`,
   `Papers.arxiv_2110_03108.map_prePieriMatrix_ncDet`,
   `Papers.arxiv_2110_03108.map_prePieriT`, `Papers.arxiv_2110_03108.schurDet`,
   `Papers.arxiv_2110_03108.schurDet_def`, `Papers.arxiv_2110_03108.schurDet_eq_det`,
   `Papers.arxiv_2110_03108.prePieriT_sub_succ_eq_schurDet`,
   `Papers.arxiv_2110_03108.firstShiftTuple`,
   `Papers.arxiv_2110_03108.firstShiftTuple_of_lt`,
   `Papers.arxiv_2110_03108.firstShiftTuple_last`,
   `Papers.arxiv_2110_03108.firstShiftTuple_injective`,
   `Papers.arxiv_2110_03108.tupleSum_firstShiftTuple`,
   `Papers.arxiv_2110_03108.secondShiftTuple`,
   `Papers.arxiv_2110_03108.secondShiftTuple_of_lt`,
   `Papers.arxiv_2110_03108.secondShiftTuple_of_ge`,
   `Papers.arxiv_2110_03108.secondShiftTuple_injective`,
   `Papers.arxiv_2110_03108.tupleSum_secondShiftTuple`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`):
* Section 1 (`Notations`): `Papers.arxiv_2110_03108.tupleSum`,
  `Papers.arxiv_2110_03108.permTuple`, `Papers.arxiv_2110_03108.prePieriMatrix`,
  `Papers.arxiv_2110_03108.prePieriT`.
* Definition 2.3: `Papers.arxiv_2110_03108.permAct`,
  `Papers.arxiv_2110_03108.permAct_def`, `Papers.arxiv_2110_03108.permAct_apply`,
  `Papers.arxiv_2110_03108.permAct_one`, `Papers.arxiv_2110_03108.permAct_mul`.
* Proposition 2.4: `Papers.arxiv_2110_03108.tupleSum_permAct`.
* Proposition 2.5: `Papers.arxiv_2110_03108.permAct_ne_of_injective`,
  `Papers.arxiv_2110_03108.permAct_eq_iff_of_injective`.
* Definition 2.6: `Papers.arxiv_2110_03108.iverson`,
  `Papers.arxiv_2110_03108.iverson_def`, `Papers.arxiv_2110_03108.iverson_true`,
  `Papers.arxiv_2110_03108.iverson_false`, `Papers.arxiv_2110_03108.iverson_eq_one_iff`,
  `Papers.arxiv_2110_03108.iverson_eq_zero_iff`, `Papers.arxiv_2110_03108.iverson_congr`,
  `Papers.arxiv_2110_03108.prod_iverson_eq_iverson_forall`.
* Lemma 2.7: `Papers.arxiv_2110_03108.iverson_ge_eq_ge_add_one`.
* Lemma 2.11, Lemma 4.8: `Papers.arxiv_2110_03108.permTuple`,
  `Papers.arxiv_2110_03108.permTuple_def`, `Papers.arxiv_2110_03108.permTuple_apply`,
  `Papers.arxiv_2110_03108.tupleSum_permTuple`.
* Lemma 2.12: `Papers.arxiv_2110_03108.tupleSum_add`.
* Definition 4.4: `Papers.arxiv_2110_03108.covers01`,
  `Papers.arxiv_2110_03108.decidableCovers01`, `Papers.arxiv_2110_03108.covers01_def`,
  `Papers.arxiv_2110_03108.covers01_iff`,
  `Papers.arxiv_2110_03108.covers01_iff_mem_pair`, `Papers.arxiv_2110_03108.covers01_self`,
  `Papers.arxiv_2110_03108.covers01_add_one`.
* Theorem 2.1, Corollary 3.5, Theorem 4.1, Corollary 4.12: `Papers.arxiv_2110_03108.natTupleSum`,
  `Papers.arxiv_2110_03108.intTupleNatSum`, `Papers.arxiv_2110_03108.zeroOneTupleSum`,
  `Papers.arxiv_2110_03108.prePieriT`, `Papers.arxiv_2110_03108.schurDet`,
  `Papers.arxiv_2110_03108.prePieriT_sub_succ_eq_schurDet`,
  `Papers.arxiv_2110_03108.firstShiftTuple`, `Papers.arxiv_2110_03108.secondShiftTuple`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section TupleSum

/-- The weight `|α| = ∑ i, α i` of an integer `n`-tuple `α : Fin n → ℤ`. -/
def tupleSum {n : ℕ} (α : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, α i

/-- Definitional expansion of `tupleSum`. -/
theorem tupleSum_def {n : ℕ} (α : Fin n → ℤ) :
    tupleSum α = ∑ i : Fin n, α i :=
  rfl

@[simp]
theorem tupleSum_zero {n : ℕ} : tupleSum (0 : Fin n → ℤ) = 0 := by
  simp [tupleSum_def]

/-- Additivity of the tuple weight `tupleSum`. -/
@[simp]
theorem tupleSum_add {n : ℕ} (α β : Fin n → ℤ) :
    tupleSum (α + β) = tupleSum α + tupleSum β := by
  simp [tupleSum_def, Finset.sum_add_distrib]

@[simp]
theorem tupleSum_sub {n : ℕ} (α β : Fin n → ℤ) :
    tupleSum (α - β) = tupleSum α - tupleSum β := by
  simp [tupleSum_def, Finset.sum_sub_distrib]

/-- Compatibility of `tupleSum` with casting a tuple `Fin n → ℕ` to `Fin n → ℤ`. -/
theorem tupleSum_natCast {n : ℕ} (β : Fin n → ℕ) :
    tupleSum (fun i ↦ (β i : ℤ)) = ((∑ i : Fin n, β i : ℕ) : ℤ) := by
  simp [tupleSum_def]

end TupleSum

section PermAct

/-- Right action of `σ : Equiv.Perm (Fin n)` on integer tuples `η : Fin n → ℤ`, given
entrywise by `(permAct η σ) i = η (σ i)`. -/
def permAct {n : ℕ} (η : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun i ↦ η (σ i)

/-- Definitional expansion of `permAct`. -/
theorem permAct_def {n : ℕ} (η : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    permAct η σ = fun i ↦ η (σ i) :=
  rfl

@[simp]
theorem permAct_apply {n : ℕ} (η : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAct η σ i = η (σ i) :=
  rfl

@[simp]
theorem permAct_one {n : ℕ} (η : Fin n → ℤ) :
    permAct η (1 : Equiv.Perm (Fin n)) = η :=
  rfl

/-- Right-action multiplication law `permAct (permAct η σ) τ = permAct η (σ * τ)`. -/
theorem permAct_mul {n : ℕ} (η : Fin n → ℤ) (σ τ : Equiv.Perm (Fin n)) :
    permAct (permAct η σ) τ = permAct η (σ * τ) :=
  rfl

/-- Permuting the entries of an integer tuple preserves its weight `tupleSum`. -/
theorem tupleSum_permAct {n : ℕ} (η : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    tupleSum (permAct η σ) = tupleSum η := by
  rw [tupleSum_def, tupleSum_def]
  exact Equiv.sum_comp σ η

/-- If all entries of `η` are distinct (`Function.Injective η`), then distinct permutations
`σ ≠ π` produce distinct tuples `permAct η σ ≠ permAct η π`. -/
theorem permAct_ne_of_injective {n : ℕ} {η : Fin n → ℤ} (hη : Function.Injective η)
    {σ π : Equiv.Perm (Fin n)} (h : σ ≠ π) :
    permAct η σ ≠ permAct η π := by
  intro heq
  apply h
  ext i
  exact Fin.val_eq_of_eq (hη (congrFun heq i))

/-- If `η` has pairwise distinct entries, then `permAct η σ = permAct η π` if and only if
`σ = π`. -/
theorem permAct_eq_iff_of_injective {n : ℕ} {η : Fin n → ℤ} (hη : Function.Injective η)
    {σ π : Equiv.Perm (Fin n)} :
    permAct η σ = permAct η π ↔ σ = π :=
  ⟨fun heq ↦ by
    by_contra hne
    exact permAct_ne_of_injective hη hne heq,
   fun h ↦ h ▸ rfl⟩

end PermAct

section Iverson

/-- The Iverson bracket `[P] ∈ ℤ`, equal to `1` if `P` holds and `0` otherwise. -/
def iverson (P : Prop) [Decidable P] : ℤ :=
  if P then 1 else 0

/-- Definitional expansion of `iverson`. -/
theorem iverson_def (P : Prop) [Decidable P] :
    iverson P = if P then 1 else 0 :=
  rfl

@[simp]
theorem iverson_true (P : Prop) [Decidable P] (h : P) : iverson P = 1 := by
  rw [iverson_def]
  simp [h]

@[simp]
theorem iverson_false (P : Prop) [Decidable P] (h : ¬ P) : iverson P = 0 := by
  rw [iverson_def]
  simp [h]

@[simp]
theorem iverson_eq_one_iff (P : Prop) [Decidable P] : iverson P = 1 ↔ P := by
  by_cases h : P <;> simp [h]

@[simp]
theorem iverson_eq_zero_iff (P : Prop) [Decidable P] : iverson P = 0 ↔ ¬ P := by
  by_cases h : P <;> simp [h]

/-- Equivalent propositions have equal Iverson brackets. -/
theorem iverson_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    iverson P = iverson Q := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

/-- The product of Iverson brackets over a finset equals the Iverson bracket of the universal
conjunction over that finset. -/
theorem prod_iverson_eq_iverson_forall {ι : Type*} (s : Finset ι) (P : ι → Prop)
    [DecidablePred P] [Decidable (∀ i ∈ s, P i)] :
    ∏ i ∈ s, iverson (P i) = iverson (∀ i ∈ s, P i) := by
  simp only [iverson_def, Finset.prod_boole]
  split_ifs <;> rfl

/-- If `u ≠ k` are integers, then `[u ≥ k] = [u ≥ k + 1]`. -/
theorem iverson_ge_eq_ge_add_one {u k : ℤ} (h : u ≠ k) :
    iverson (u ≥ k) = iverson (u ≥ k + 1) := by
  apply iverson_congr
  omega

end Iverson

section Covers01

/-- Covering relation `u ▷eq v` on `ℤ`, defined by `u - v = 0 ∨ u - v = 1`. -/
def covers01 (u v : ℤ) : Prop :=
  u - v = 0 ∨ u - v = 1

/-- Decidability instance for `covers01`. -/
instance decidableCovers01 (u v : ℤ) : Decidable (covers01 u v) :=
  inferInstanceAs (Decidable (u - v = 0 ∨ u - v = 1))

/-- Definitional expansion of `covers01`. -/
theorem covers01_def (u v : ℤ) :
    covers01 u v ↔ u - v = 0 ∨ u - v = 1 :=
  Iff.rfl

@[simp]
theorem covers01_iff (u v : ℤ) :
    covers01 u v ↔ u = v ∨ u = v + 1 := by
  rw [covers01_def]
  omega

/-- Equivalent characterization `covers01 u v ↔ u - v ∈ ({0, 1} : Finset ℤ)`. -/
theorem covers01_iff_mem_pair (u v : ℤ) :
    covers01 u v ↔ u - v ∈ ({0, 1} : Finset ℤ) := by
  rw [covers01_def]
  simp

/-- Reflexivity of `covers01`. -/
theorem covers01_self (u : ℤ) : covers01 u u := by
  simp

/-- Any integer `v + 1` satisfies `covers01 (v + 1) v`. -/
theorem covers01_add_one (v : ℤ) : covers01 (v + 1) v := by
  simp

end Covers01

section PermTuple

/-- The integer `n`-tuple `overline(σ)` associated to `σ : Equiv.Perm (Fin n)`, with `i`-th
entry `(σ i : ℤ) + 1` (corresponding to `1`-based permutation values `σ(1), ..., σ(n)`). -/
def permTuple {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun i ↦ ((σ i : ℕ) : ℤ) + 1

/-- Definitional expansion of `permTuple`. -/
theorem permTuple_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permTuple σ = fun i ↦ ((σ i : ℕ) : ℤ) + 1 :=
  rfl

@[simp]
theorem permTuple_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permTuple σ i = ((σ i : ℕ) : ℤ) + 1 :=
  rfl

/-- Weight of the permutation tuple `permTuple σ`. -/
theorem tupleSum_permTuple {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    tupleSum (permTuple σ) = ∑ i : Fin n, (((i : ℕ) : ℤ) + 1) := by
  rw [tupleSum_def]
  simpa [permTuple_def] using Equiv.sum_comp σ (fun i : Fin n ↦ (((i : ℕ) : ℤ) + 1))

end PermTuple

section SummationDomains

/-- The finite set of all `n`-tuples `β : Fin n → ℕ` with sum `p`. -/
def natTupleSum (n p : ℕ) : Finset (Fin n → ℕ) :=
  Finset.Nat.antidiagonalTuple n p

/-- Definitional expansion of `natTupleSum`. -/
theorem natTupleSum_def (n p : ℕ) :
    natTupleSum n p = Finset.Nat.antidiagonalTuple n p :=
  rfl

@[simp]
theorem mem_natTupleSum_iff {n p : ℕ} {β : Fin n → ℕ} :
    β ∈ natTupleSum n p ↔ ∑ i : Fin n, β i = p :=
  Finset.Nat.mem_antidiagonalTuple

/-- The finite set of all integer `n`-tuples `β : Fin n → ℤ` with nonnegative entries and
weight `tupleSum β = p`. Empty when `p < 0`. -/
def intTupleNatSum (n : ℕ) (p : ℤ) : Finset (Fin n → ℤ) :=
  if 0 ≤ p then
    (Finset.Nat.antidiagonalTuple n p.toNat).image (fun β i ↦ (β i : ℤ))
  else
    ∅

/-- Definitional expansion of `intTupleNatSum`. -/
theorem intTupleNatSum_def (n : ℕ) (p : ℤ) :
    intTupleNatSum n p =
      if 0 ≤ p then
        (Finset.Nat.antidiagonalTuple n p.toNat).image (fun β i ↦ (β i : ℤ))
      else
        ∅ :=
  rfl

/-- For negative `p`, `intTupleNatSum n p` is empty. -/
theorem intTupleNatSum_of_neg {n : ℕ} {p : ℤ} (hp : p < 0) :
    intTupleNatSum n p = ∅ := by
  simp [intTupleNatSum_def, not_le.mpr hp]

/-- For `0 ≤ p`, `intTupleNatSum n p` is the cast image of
`Finset.Nat.antidiagonalTuple n p.toNat`. -/
theorem intTupleNatSum_of_nonneg {n : ℕ} {p : ℤ} (hp : 0 ≤ p) :
    intTupleNatSum n p =
      (Finset.Nat.antidiagonalTuple n p.toNat).image (fun β i ↦ (β i : ℤ)) := by
  simp [intTupleNatSum_def, hp]

@[simp]
theorem mem_intTupleNatSum_iff {n : ℕ} {p : ℤ} {β : Fin n → ℤ} :
    β ∈ intTupleNatSum n p ↔ (∀ i : Fin n, 0 ≤ β i) ∧ tupleSum β = p := by
  by_cases hp : 0 ≤ p
  · rw [intTupleNatSum_of_nonneg hp, Finset.mem_image]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨fun i ↦ Int.natCast_nonneg (γ i), ?_⟩
      rw [tupleSum_natCast, Finset.Nat.mem_antidiagonalTuple.mp hγ, Int.toNat_of_nonneg hp]
    · rintro ⟨hnonneg, hsum⟩
      refine ⟨fun i ↦ (β i).toNat, ?_, ?_⟩
      · rw [Finset.Nat.mem_antidiagonalTuple]
        apply Int.ofNat.inj
        calc
          ((∑ i : Fin n, (β i).toNat : ℕ) : ℤ) = ∑ i : Fin n, ((β i).toNat : ℤ) := by simp
          _ = ∑ i : Fin n, β i := Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnonneg i)
          _ = p := hsum
          _ = (p.toNat : ℤ) := (Int.toNat_of_nonneg hp).symm
      · ext i
        exact Int.toNat_of_nonneg (hnonneg i)
  · rw [intTupleNatSum_of_neg (lt_of_not_ge hp)]
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hnonneg hsum
    apply hp
    rw [← hsum, tupleSum_def]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i

/-- Reindexing a sum over `intTupleNatSum n (p : ℤ)` to a sum over `natTupleSum n p`. -/
theorem sum_intTupleNatSum_ofNat {M : Type*} [AddCommMonoid M] (n p : ℕ)
    (f : (Fin n → ℤ) → M) :
    ∑ β ∈ intTupleNatSum n (p : ℤ), f β =
      ∑ β ∈ natTupleSum n p, f (fun i ↦ (β i : ℤ)) := by
  rw [intTupleNatSum_of_nonneg (Int.natCast_nonneg p), Int.toNat_natCast, natTupleSum_def,
    Finset.sum_image]
  intro γ₁ _ γ₂ _ heq
  ext i
  exact Int.ofNat.inj (congrFun heq i)

/-- The finite set of all `{0, 1}`-valued `n`-tuples `β : Fin n → ℤ` with weight `p`. -/
def zeroOneTupleSum (n p : ℕ) : Finset (Fin n → ℤ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard p).image (fun S i ↦ if i ∈ S then 1 else 0)

/-- Definitional expansion of `zeroOneTupleSum`. -/
theorem zeroOneTupleSum_def (n p : ℕ) :
    zeroOneTupleSum n p =
      ((Finset.univ : Finset (Fin n)).powersetCard p).image
        (fun S i ↦ if i ∈ S then 1 else 0) :=
  rfl

@[simp]
theorem mem_zeroOneTupleSum_iff {n p : ℕ} {β : Fin n → ℤ} :
    β ∈ zeroOneTupleSum n p ↔ (∀ i : Fin n, β i = 0 ∨ β i = 1) ∧ tupleSum β = (p : ℤ) := by
  rw [zeroOneTupleSum_def, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ S <;> simp [hi]
    · rw [tupleSum_def]
      simp [hS.2]
  · rintro ⟨h01, hsum⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ β i = 1)
    have hβ : (fun i : Fin n ↦ if i ∈ S then (1 : ℤ) else 0) = β := by
      ext i
      rcases h01 i with h0 | h1
      · simp [S, h0]
      · simp [S, h1]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, ?_⟩, hβ⟩
    apply Int.ofNat.inj
    have hsumS : ∑ i : Fin n, (if i ∈ S then (1 : ℤ) else 0) = (p : ℤ) := by
      simpa [hβ, tupleSum_def] using hsum
    simpa [S, Finset.sum_boole] using hsumS

end SummationDomains

section PrePieriDeterminants

/-- Matrix `(h (α i + η j) i)_{i, j}` over a type `R`. -/
def prePieriMatrix {R : Type*} {n : ℕ} (h : ℤ → Fin n → R)
    (α η : Fin n → ℤ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ h (α i + η j) i

/-- Definitional expansion of `prePieriMatrix`. -/
theorem prePieriMatrix_def {R : Type*} {n : ℕ} (h : ℤ → Fin n → R)
    (α η : Fin n → ℤ) :
    prePieriMatrix h α η = Matrix.of fun i j ↦ h (α i + η j) i :=
  rfl

@[simp]
theorem prePieriMatrix_apply {R : Type*} {n : ℕ} (h : ℤ → Fin n → R)
    (α η : Fin n → ℤ) (i j : Fin n) :
    prePieriMatrix h α η i j = h (α i + η j) i :=
  rfl

/-- The noncommutative pre-Pieri determinant
`t_α = ncDet ((h (α i + j + 1) i)_{i, j})` over an associative ring `R`. -/
def prePieriT {R : Type*} [Ring R] {n : ℕ} (h : ℤ → Fin n → R) (α : Fin n → ℤ) : R :=
  (prePieriMatrix h α (fun j ↦ ((j : ℕ) : ℤ) + 1)).ncDet

/-- Definitional expansion of `prePieriT`. -/
theorem prePieriT_def {R : Type*} [Ring R] {n : ℕ} (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    prePieriT h α = (prePieriMatrix h α (fun j ↦ ((j : ℕ) : ℤ) + 1)).ncDet :=
  rfl

/-- Over a commutative ring `R`, `prePieriT h α` coincides with the classical determinant
`Matrix.det`. -/
theorem prePieriT_eq_det {R : Type*} [CommRing R] {n : ℕ} (h : ℤ → Fin n → R)
    (α : Fin n → ℤ) :
    prePieriT h α = (prePieriMatrix h α (fun j ↦ ((j : ℕ) : ℤ) + 1)).det := by
  rw [prePieriT_def, Matrix.ncDet_eq_det]

/-- Naturality of `(prePieriMatrix h α η).ncDet` under a ring homomorphism `f : R →+* S`. -/
theorem map_prePieriMatrix_ncDet {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (h : ℤ → Fin n → R) (α η : Fin n → ℤ) :
    f (prePieriMatrix h α η).ncDet =
      (prePieriMatrix (fun k i ↦ f (h k i)) α η).ncDet := by
  rw [Matrix.map_ncDet]
  congr 1

/-- Naturality of `prePieriT` under a ring homomorphism `f : R →+* S`. -/
theorem map_prePieriT {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {n : ℕ}
    (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    f (prePieriT h α) = prePieriT (fun k i ↦ f (h k i)) α := by
  rw [prePieriT_def, prePieriT_def, map_prePieriMatrix_ncDet]

/-- The noncommutative Jacobi–Trudi / Schur determinant
`s_μ = ncDet ((h (μ i + j - i) i)_{i, j : Fin m})` for `m ≤ n` over an associative ring `R`. -/
def schurDet {R : Type*} [Ring R] {n m : ℕ} (hm : m ≤ n) (h : ℤ → Fin n → R)
    (μ : Fin m → ℤ) : R :=
  (Matrix.of fun i j : Fin m ↦
    h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) (Fin.castLE hm i)).ncDet

/-- Definitional expansion of `schurDet`. -/
theorem schurDet_def {R : Type*} [Ring R] {n m : ℕ} (hm : m ≤ n) (h : ℤ → Fin n → R)
    (μ : Fin m → ℤ) :
    schurDet hm h μ =
      (Matrix.of fun i j : Fin m ↦
        h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) (Fin.castLE hm i)).ncDet :=
  rfl

/-- Over a commutative ring `R`, `schurDet` coincides with the classical determinant
`Matrix.det`. -/
theorem schurDet_eq_det {R : Type*} [CommRing R] {n m : ℕ} (hm : m ≤ n) (h : ℤ → Fin n → R)
    (μ : Fin m → ℤ) :
    schurDet hm h μ =
      (Matrix.of fun i j : Fin m ↦
        h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) (Fin.castLE hm i)).det := by
  rw [schurDet_def, Matrix.ncDet_eq_det]

/-- Reindexing bridge between `prePieriT` and `schurDet`: shifting `μ i` by `-(i + 1)` turns
`prePieriT` into `schurDet le_rfl`. -/
theorem prePieriT_sub_succ_eq_schurDet {R : Type*} [Ring R] {n : ℕ} (h : ℤ → Fin n → R)
    (μ : Fin n → ℤ) :
    prePieriT h (fun i ↦ μ i - ((i : ℕ) : ℤ) - 1) = schurDet le_rfl h μ := by
  rw [prePieriT_def, schurDet_def]
  congr 1
  ext i j
  simp only [prePieriMatrix_apply, Matrix.of_apply, Fin.castLE_rfl, id_eq]
  congr 1
  ring

end PrePieriDeterminants

section ShiftTuples

/-- The shift tuple `η = (1, 2, ..., n - 1, n + p)` appearing in the first pre-Pieri rule
(in `0`-based indexing, `(j : ℤ) + 1 + (if j + 1 = n then p else 0)`). -/
def firstShiftTuple (n p : ℕ) : Fin n → ℤ :=
  fun j ↦ ((j : ℕ) : ℤ) + 1 + if (j : ℕ) + 1 = n then (p : ℤ) else 0

/-- Definitional expansion of `firstShiftTuple`. -/
theorem firstShiftTuple_def (n p : ℕ) :
    firstShiftTuple n p =
      fun j : Fin n ↦ ((j : ℕ) : ℤ) + 1 + if (j : ℕ) + 1 = n then (p : ℤ) else 0 :=
  rfl

/-- Evaluation of `firstShiftTuple` at indices strictly before the last index. -/
@[simp]
theorem firstShiftTuple_of_lt {n p : ℕ} {j : Fin n} (hj : (j : ℕ) + 1 < n) :
    firstShiftTuple n p j = ((j : ℕ) : ℤ) + 1 := by
  rw [firstShiftTuple_def]
  simp [hj.ne]

/-- Evaluation of `firstShiftTuple` at the last index `Fin.last n`. -/
@[simp]
theorem firstShiftTuple_last (n p : ℕ) :
    firstShiftTuple (n + 1) p (Fin.last n) = (n : ℤ) + 1 + (p : ℤ) := by
  rw [firstShiftTuple_def]
  simp

/-- All entries of `firstShiftTuple n p` are pairwise distinct. -/
theorem firstShiftTuple_injective (n p : ℕ) :
    Function.Injective (firstShiftTuple n p) := by
  intro i j hij
  dsimp [firstShiftTuple] at hij
  split_ifs at hij with hi hj <;> ext <;> omega

/-- Weight of `firstShiftTuple n p` for `0 < n`. -/
theorem tupleSum_firstShiftTuple {n : ℕ} (hn : 0 < n) (p : ℕ) :
    tupleSum (firstShiftTuple n p) =
      (∑ j : Fin n, (((j : ℕ) : ℤ) + 1)) + (p : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [tupleSum_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hlt (i : Fin m) : ((i.castSucc : Fin (m + 1)) : ℕ) + 1 < m + 1 := by
    simp only [Fin.val_castSucc]
    omega
  simp only [firstShiftTuple_of_lt (hlt _), firstShiftTuple_last, Fin.val_castSucc, Fin.val_last]
  ring

/-- The shift tuple `ξ = (1, 2, ..., n - p, n - p + 2, ..., n + 1)` appearing in the second
pre-Pieri rule (in `0`-based indexing, `(j : ℤ) + 1 + (if n - p ≤ j then 1 else 0)`). -/
def secondShiftTuple (n p : ℕ) : Fin n → ℤ :=
  fun j ↦ ((j : ℕ) : ℤ) + 1 + if n - p ≤ (j : ℕ) then 1 else 0

/-- Definitional expansion of `secondShiftTuple`. -/
theorem secondShiftTuple_def (n p : ℕ) :
    secondShiftTuple n p =
      fun j : Fin n ↦ ((j : ℕ) : ℤ) + 1 + if n - p ≤ (j : ℕ) then 1 else 0 :=
  rfl

/-- Evaluation of `secondShiftTuple` at indices `j < n - p`. -/
@[simp]
theorem secondShiftTuple_of_lt {n p : ℕ} {j : Fin n} (hj : (j : ℕ) < n - p) :
    secondShiftTuple n p j = ((j : ℕ) : ℤ) + 1 := by
  rw [secondShiftTuple_def]
  simp [not_le.mpr hj]

/-- Evaluation of `secondShiftTuple` at indices `n - p ≤ j`. -/
@[simp]
theorem secondShiftTuple_of_ge {n p : ℕ} {j : Fin n} (hj : n - p ≤ (j : ℕ)) :
    secondShiftTuple n p j = ((j : ℕ) : ℤ) + 2 := by
  rw [secondShiftTuple_def]
  simp only [hj, ↓reduceIte]
  ring

/-- All entries of `secondShiftTuple n p` are pairwise distinct. -/
theorem secondShiftTuple_injective (n p : ℕ) :
    Function.Injective (secondShiftTuple n p) := by
  intro i j hij
  dsimp [secondShiftTuple] at hij
  split_ifs at hij with hi hj <;> ext <;> omega

/-- Weight of `secondShiftTuple n p` when `p ≤ n`. -/
theorem tupleSum_secondShiftTuple {n p : ℕ} (hp : p ≤ n) :
    tupleSum (secondShiftTuple n p) =
      (∑ j : Fin n, (((j : ℕ) : ℤ) + 1)) + (p : ℤ) := by
  rw [tupleSum_def]
  have hfun : (fun j : Fin n ↦ secondShiftTuple n p j) =
      fun j : Fin n ↦ (((j : ℕ) : ℤ) + 1) + if n - p ≤ (j : ℕ) then 1 else 0 := by
    funext j
    rw [secondShiftTuple_def]
  rw [hfun, Finset.sum_add_distrib]
  congr 1
  have hcard : (Finset.univ.filter fun j : Fin n ↦ n - p ≤ (j : ℕ)).card = p := by
    have hbij :
        Finset.univ.filter (fun j : Fin n ↦ n - p ≤ (j : ℕ)) =
          (Finset.univ : Finset (Fin p)).image fun k ↦ ⟨n - p + (k : ℕ), by omega⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        refine ⟨⟨(j : ℕ) - (n - p), by omega⟩, ?_⟩
        ext
        simp only
        omega
      · rintro ⟨k, rfl⟩
        simp
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ hk
      ext
      have hval := congrArg Fin.val hk
      simp only at hval
      omega
  calc
    ∑ j : Fin n, (if n - p ≤ (j : ℕ) then (1 : ℤ) else 0)
        = ((Finset.univ.filter fun j : Fin n ↦ n - p ≤ (j : ℕ)).card : ℤ) := by
          simp
    _ = (p : ℤ) := by rw [hcard]

end ShiftTuples

end Papers.arxiv_2110_03108
