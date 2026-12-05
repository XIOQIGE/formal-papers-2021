module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Alizadeh, S. P. Glasby, Cheryl E.
   Praeger, "Sequences of linear codes where the rate times distance grows rapidly",
   arXiv:2110.01277 (v1), https://arxiv.org/abs/2110.01277. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Positivity
import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Hamming

/-!
# Definitions for Bounded Linear Codes and Code Parameters

This module defines the basic code invariants (`codeRate`, `rateTimesDist`), the `IsUBounded` and
`IsBounded` predicates, and the cyclic block generator step (`nextGenVec`, `nextBasisVecs`,
`nextCode`), along with elementary bounds and unique nearest-codeword decoding. Following standard
coding-theoretic convention for `[n, k, d]`-codes and `k⁻¹`, `IsUBounded` includes `1 ≤ k`.

## Main declarations

* `Papers.arxiv_2110_01277.codeRate` and `Papers.arxiv_2110_01277.rateTimesDist`: the
  information rate `k / n` and the rate-times-distance product `k * d / n`.
* `Papers.arxiv_2110_01277.rateTimesDist_le_min`: `k * d / n ≤ min k d`.
* `Papers.arxiv_2110_01277.hammingDist_lt_of_lt_half_minDist` and
  `Papers.arxiv_2110_01277.eq_of_hammingDist_lt_half_minDist`: nearest-codeword property and
  unique decoding below half the minimum distance.
* `Papers.arxiv_2110_01277.IsUBounded` and `Papers.arxiv_2110_01277.IsBounded`: $u$-boundedness
  of a linear code relative to an ordered basis.
* `Papers.arxiv_2110_01277.nextGenVec`, `Papers.arxiv_2110_01277.nextBasisVecs`, and
  `Papers.arxiv_2110_01277.nextCode`: cyclic block construction extending a linear code of length
  `n` and dimension `k` to a linear code of length `(k + 1) * n`.

## Source correspondence

* Section 1 (`main.tex:135-160`, `arXiv:2110.01277v1`): parameters `[n, k, d]`, rate `k / n`,
  `k * d / n ≤ min k d ≤ n`.
* Section 2 (`main.tex:205-210`, `arXiv:2110.01277v1`): nearest-codeword decoding when `< d / 2`
  errors occur.
* Section 3, `Definition \ref{defadm}` (`main.tex:260-272`, `arXiv:2110.01277v1`): `IsUBounded`,
  `IsBounded`.
* Section 3, `Construction \ref{conadm}` (`main.tex:281-315`, `arXiv:2110.01277v1`):
  `nextBasisVecs`, `nextCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01277

open TauCeti

section CodeParameters

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The information rate `dim C / length` of a linear code `C : LinearCode F ι`. -/
noncomputable def codeRate (C : LinearCode F ι) : ℚ :=
  (Module.finrank F C : ℚ) / (Fintype.card ι : ℚ)

/-- Definitional equation for `codeRate`. -/
theorem codeRate_def (C : LinearCode F ι) :
    codeRate C = (Module.finrank F C : ℚ) / (Fintype.card ι : ℚ) := by
  unfold codeRate
  rfl

/-- The product of information rate and minimum distance, `(dim C * minDist C) / length`. -/
noncomputable def rateTimesDist [DecidableEq F] (C : LinearCode F ι) : ℚ :=
  (Module.finrank F C : ℚ) * (Set.hammingMinDist (C : Set (ι → F)) : ℚ) /
    (Fintype.card ι : ℚ)

/-- Definitional equation for `rateTimesDist`. -/
theorem rateTimesDist_def [DecidableEq F] (C : LinearCode F ι) :
    rateTimesDist C =
      (Module.finrank F C : ℚ) * (Set.hammingMinDist (C : Set (ι → F)) : ℚ) /
        (Fintype.card ι : ℚ) := by
  unfold rateTimesDist
  rfl

/-- `rateTimesDist C` equals `codeRate C * minDist C`. -/
theorem rateTimesDist_eq_codeRate_mul [DecidableEq F] (C : LinearCode F ι) :
    rateTimesDist C = codeRate C * (Set.hammingMinDist (C : Set (ι → F)) : ℚ) := by
  rw [rateTimesDist_def, codeRate_def, div_mul_eq_mul_div]

/-- Real-valued cast of `rateTimesDist C`. -/
theorem cast_rateTimesDist [DecidableEq F] (C : LinearCode F ι) :
    ((rateTimesDist C : ℚ) : ℝ) =
      (Module.finrank F C : ℝ) * (Set.hammingMinDist (C : Set (ι → F)) : ℝ) /
        (Fintype.card ι : ℝ) := by
  simp [rateTimesDist_def]

/-- For the zero code `⊥`, `rateTimesDist ⊥ = 0`. -/
@[simp]
theorem rateTimesDist_bot [DecidableEq F] : rateTimesDist (⊥ : LinearCode F ι) = 0 := by
  simp [rateTimesDist_def]

/-- Nonnegativity of `rateTimesDist`. -/
theorem rateTimesDist_nonneg [DecidableEq F] (C : LinearCode F ι) : 0 ≤ rateTimesDist C := by
  rw [rateTimesDist_def]
  positivity

/-- The rate-times-distance quantity satisfies `k * d / n ≤ min k d`. -/
theorem rateTimesDist_le_min [DecidableEq F] [Nonempty ι] (C : LinearCode F ι) :
    rateTimesDist C ≤
      min (Module.finrank F C : ℚ) (Set.hammingMinDist (C : Set (ι → F)) : ℚ) := by
  rw [rateTimesDist_def]
  have hn_pos : (0 : ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hk_le : (Module.finrank F C : ℚ) ≤ Fintype.card ι := by
    exact_mod_cast (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)
  by_cases hC : C = ⊥
  · subst hC
    simp
  · have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
    have hk_pos : 1 ≤ Module.finrank F C := by
      have : 0 < Module.finrank F C := Module.finrank_pos
      omega
    have hsing : Module.finrank F C + Set.hammingMinDist (C : Set (ι → F)) ≤
        Fintype.card ι + 1 :=
      TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
    have hd_le : (Set.hammingMinDist (C : Set (ι → F)) : ℚ) ≤ Fintype.card ι := by
      exact_mod_cast (show Set.hammingMinDist (C : Set (ι → F)) ≤ Fintype.card ι by omega)
    rw [le_min_iff]
    constructor
    · rw [div_le_iff₀ hn_pos]
      exact mul_le_mul_of_nonneg_left hd_le (Nat.cast_nonneg _)
    · rw [div_le_iff₀ hn_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg _)

/-- The rate-times-distance quantity is at most the code length `n`. -/
theorem rateTimesDist_le_card [DecidableEq F] [Nonempty ι] (C : LinearCode F ι) :
    rateTimesDist C ≤ Fintype.card ι := by
  have hk_le : (Module.finrank F C : ℚ) ≤ Fintype.card ι := by
    exact_mod_cast (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)
  exact (rateTimesDist_le_min C).trans ((min_le_left _ _).trans hk_le)

/-- If strictly fewer than `d(C) / 2` coordinates of a codeword `x ∈ C` are altered to form `r`,
then `r` is strictly closer in Hamming distance to `x` than to any other codeword `y ∈ C`. -/
theorem hammingDist_lt_of_lt_half_minDist [DecidableEq F] (C : LinearCode F ι) {r x y : ι → F}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y)
    (hrx : (hammingDist r x : ℝ) < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    hammingDist r x < hammingDist r y := by
  have hd : Set.hammingMinDist (C : Set (ι → F)) ≤ hammingDist x y :=
    Set.hammingMinDist_le hx hy hxy
  have htri : hammingDist x y ≤ hammingDist x r + hammingDist r y :=
    hammingDist_triangle x r y
  rw [hammingDist_comm x r] at htri
  have hcast : (Set.hammingMinDist (C : Set (ι → F)) : ℝ) ≤
      (hammingDist r x : ℝ) + (hammingDist r y : ℝ) := by
    exact_mod_cast hd.trans htri
  have hlt_real : (hammingDist r x : ℝ) < (hammingDist r y : ℝ) := by linarith
  exact_mod_cast hlt_real

/-- Unique nearest-codeword decoding when strictly fewer than `d(C) / 2` coordinates differ. -/
theorem eq_of_hammingDist_lt_half_minDist [DecidableEq F] (C : LinearCode F ι) {r x y : ι → F}
    (hx : x ∈ C) (hy : y ∈ C)
    (hrx : (hammingDist r x : ℝ) < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2)
    (hry : (hammingDist r y : ℝ) < (Set.hammingMinDist (C : Set (ι → F)) : ℝ) / 2) :
    x = y := by
  by_contra hxy
  exact (lt_irrefl (hammingDist r y))
    ((hammingDist_lt_of_lt_half_minDist C hy hx (Ne.symm hxy) hry).trans
      (hammingDist_lt_of_lt_half_minDist C hx hy hxy hrx))

end CodeParameters

section BoundedDef

variable {F : Type*} [Field F] [DecidableEq F]

/-- An `[n, k, d]`-linear code `C` is `u`-bounded relative to an ordered basis `B` if `u ≥ 1`,
`k ≥ 1`, each basis vector has Hamming weight `u`, their sum has Hamming weight `d(C)`, and
`u ≥ d(C) * (1 + k⁻¹)`. -/
structure IsUBounded {n k : ℕ} (u : ℕ) (C : LinearCode F (Fin n))
    (B : Module.Basis (Fin k) F C) : Prop where
  /-- Positivity of the basis-weight parameter `u`. -/
  u_pos : 1 ≤ u
  /-- Positivity of the code dimension `k`. -/
  k_pos : 1 ≤ k
  /-- Every vector in the ordered basis `B` has Hamming weight `u`. -/
  weight_basis : ∀ j : Fin k, hammingNorm (B j : Fin n → F) = u
  /-- The sum of all basis vectors in `B` attains the minimum Hamming distance of `C`. -/
  weight_sum :
    hammingNorm (∑ j : Fin k, (B j : Fin n → F)) =
      Set.hammingMinDist (C : Set (Fin n → F))
  /-- Lower bound `d(C) * (1 + k⁻¹) ≤ u` relating `u`, minimum distance, and dimension. -/
  bound :
    (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (k : ℚ)⁻¹) ≤ u

/-- Unfolding characterization of `IsUBounded`. -/
@[simp]
theorem isUBounded_iff {n k : ℕ} {u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} :
    IsUBounded u C B ↔
      1 ≤ u ∧ 1 ≤ k ∧
      (∀ j : Fin k, hammingNorm (B j : Fin n → F) = u) ∧
      hammingNorm (∑ j : Fin k, (B j : Fin n → F)) =
        Set.hammingMinDist (C : Set (Fin n → F)) ∧
      (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (k : ℚ)⁻¹) ≤ u :=
  ⟨fun h ↦ ⟨h.u_pos, h.k_pos, h.weight_basis, h.weight_sum, h.bound⟩,
    fun ⟨hu, hk, hwb, hws, hb⟩ ↦ ⟨hu, hk, hwb, hws, hb⟩⟩

/-- Integer-multiplication equivalence for the rational boundedness inequality `d * (1 + k⁻¹) ≤ u`
when `1 ≤ k`. -/
theorem rat_bounded_ineq_iff {k d u : ℕ} (hk : 1 ≤ k) :
    (d : ℚ) * (1 + (k : ℚ)⁻¹) ≤ u ↔ (k + 1) * d ≤ k * u := by
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have h1 : (d : ℚ) * (1 + (k : ℚ)⁻¹) = ((k + 1 : ℕ) * d : ℚ) / (k : ℚ) := by
    field_simp
    push_cast
    ring
  rw [h1, div_le_iff₀ hk_pos]
  norm_cast
  rw [mul_comm (u : ℕ) k]

/-- Natural-number characterization of `IsUBounded`. -/
theorem isUBounded_iff_nat {n k : ℕ} {u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} :
    IsUBounded u C B ↔
      1 ≤ u ∧ 1 ≤ k ∧
      (∀ j : Fin k, hammingNorm (B j : Fin n → F) = u) ∧
      hammingNorm (∑ j : Fin k, (B j : Fin n → F)) =
        Set.hammingMinDist (C : Set (Fin n → F)) ∧
      (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) ≤ k * u := by
  rw [isUBounded_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hk ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ rat_bounded_ineq_iff hk

/-- A linear code `C` is bounded if there exist `u` and an ordered basis `B` such that `C` is
`u`-bounded relative to `B`. -/
def IsBounded {n : ℕ} (C : LinearCode F (Fin n)) : Prop :=
  ∃ (u k : ℕ) (B : Module.Basis (Fin k) F C), IsUBounded u C B

/-- Definitional characterization of `IsBounded`. -/
theorem isBounded_def {n : ℕ} (C : LinearCode F (Fin n)) :
    IsBounded C ↔ ∃ (u k : ℕ) (B : Module.Basis (Fin k) F C), IsUBounded u C B := by
  unfold IsBounded
  rfl

end BoundedDef

section BlockHelpers

variable {F : Type*}

/-- Assemble `m` vectors of length `n` into a single vector of length `m * n` via
`finProdFinEquiv`. -/
def blockVec {m n : ℕ} (v : Fin m → (Fin n → F)) : Fin (m * n) → F :=
  fun p ↦ v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Extract the `r`-th block of length `n` from a vector of length `m * n`. -/
def blockSlice {m n : ℕ} (w : Fin (m * n) → F) (r : Fin m) : Fin n → F :=
  fun c ↦ w (finProdFinEquiv (r, c))

/-- Definitional formula for `blockVec`. -/
theorem blockVec_def {m n : ℕ} (v : Fin m → (Fin n → F)) :
    blockVec v = fun p ↦ v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  unfold blockVec
  rfl

/-- Definitional formula for `blockSlice`. -/
theorem blockSlice_def {m n : ℕ} (w : Fin (m * n) → F) (r : Fin m) :
    blockSlice w r = fun c ↦ w (finProdFinEquiv (r, c)) := by
  unfold blockSlice
  rfl

@[simp]
theorem blockVec_apply {m n : ℕ} (v : Fin m → (Fin n → F)) (r : Fin m) (c : Fin n) :
    blockVec v (finProdFinEquiv (r, c)) = v r c := by
  rw [blockVec_def]
  simp

@[simp]
theorem blockSlice_apply {m n : ℕ} (w : Fin (m * n) → F) (r : Fin m) (c : Fin n) :
    blockSlice w r c = w (finProdFinEquiv (r, c)) := by
  rw [blockSlice_def]

@[simp]
theorem blockSlice_blockVec {m n : ℕ} (v : Fin m → (Fin n → F)) (r : Fin m) :
    blockSlice (blockVec v) r = v r := by
  ext c
  simp

@[simp]
theorem blockVec_blockSlice {m n : ℕ} (w : Fin (m * n) → F) :
    blockVec (blockSlice w) = w := by
  ext p
  rw [blockVec_def]
  dsimp only
  rw [blockSlice_apply]
  have hp : finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2) = p :=
    finProdFinEquiv.apply_symm_apply p
  rw [hp]

@[simp]
theorem blockVec_zero [Zero F] {m n : ℕ} :
    blockVec (0 : Fin m → (Fin n → F)) = 0 := by
  ext p
  rw [blockVec_def]
  rfl

@[simp]
theorem blockVec_add [Add F] {m n : ℕ} (u v : Fin m → (Fin n → F)) :
    blockVec (u + v) = blockVec u + blockVec v := by
  ext p
  rw [blockVec_def, Pi.add_apply, blockVec_def, blockVec_def]
  rfl

@[simp]
theorem blockVec_smul [SMul F F] {m n : ℕ} (c : F) (v : Fin m → (Fin n → F)) :
    blockVec (c • v) = c • blockVec v := by
  ext p
  rw [blockVec_def, Pi.smul_apply, blockVec_def]
  rfl

@[simp]
theorem blockSlice_zero [Zero F] {m n : ℕ} (r : Fin m) :
    blockSlice (0 : Fin (m * n) → F) r = 0 := by
  ext c
  rw [blockSlice_apply]
  rfl

@[simp]
theorem blockSlice_add [Add F] {m n : ℕ} (u v : Fin (m * n) → F) (r : Fin m) :
    blockSlice (u + v) r = blockSlice u r + blockSlice v r := by
  ext c
  simp only [blockSlice_apply, Pi.add_apply]

@[simp]
theorem blockSlice_smul [SMul F F] {m n : ℕ} (c : F) (w : Fin (m * n) → F) (r : Fin m) :
    blockSlice (c • w) r = c • blockSlice w r := by
  ext c'
  simp only [blockSlice_apply, Pi.smul_apply]

@[simp]
theorem blockSlice_sum [AddCommMonoid F] {ι : Type*} (s : Finset ι) {m n : ℕ}
    (f : ι → Fin (m * n) → F) (r : Fin m) :
    blockSlice (∑ i ∈ s, f i) r = ∑ i ∈ s, blockSlice (f i) r := by
  ext c
  rw [blockSlice_apply, Finset.sum_apply, Finset.sum_apply]
  simp_rw [blockSlice_apply]

/-- `blockVec` vanishes iff every block vanishes. -/
theorem blockVec_eq_zero_iff [Zero F] {m n : ℕ} (v : Fin m → (Fin n → F)) :
    blockVec v = 0 ↔ ∀ r, v r = 0 := by
  constructor
  · intro h r
    rw [← blockSlice_blockVec v r, h, blockSlice_zero]
  · intro h
    ext p
    rw [blockVec_def]
    dsimp only
    rw [h]
    rfl

/-- A vector of length `m * n` vanishes iff all `m` blocks vanish. -/
theorem eq_zero_iff_forall_blockSlice [Zero F] {m n : ℕ} (w : Fin (m * n) → F) :
    w = 0 ↔ ∀ r, blockSlice w r = 0 := by
  constructor
  · intro h r
    rw [h, blockSlice_zero]
  · intro h
    rw [← blockVec_blockSlice w, blockVec_eq_zero_iff]
    exact h

/-- Hamming weight of a block-assembled vector is the sum of its block weights. -/
theorem hammingNorm_blockSlice_sum [Zero F] [DecidableEq F] {m n : ℕ} (w : Fin (m * n) → F) :
    hammingNorm w = ∑ r : Fin m, hammingNorm (blockSlice w r) := by
  have hcomp : hammingNorm w = hammingNorm (w ∘ finProdFinEquiv) :=
    (Equiv.hammingNorm_comp finProdFinEquiv w).symm
  rw [hcomp]
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rfl

/-- Hamming weight of `blockVec v` is the sum of the Hamming weights of `v r`. -/
@[simp]
theorem hammingNorm_blockVec [Zero F] [DecidableEq F] {m n : ℕ} (v : Fin m → (Fin n → F)) :
    hammingNorm (blockVec v) = ∑ r : Fin m, hammingNorm (v r) := by
  simp [hammingNorm_blockSlice_sum]

end BlockHelpers

section Construction

/-- Cyclic index difference `(r - i) - 1 : Fin k` when `r ≠ i` in `Fin (k + 1)`, indexing the
nonzero blocks of the cyclic block generators. -/
def cycDiffIdx {k : ℕ} (r i : Fin (k + 1)) (h : r ≠ i) : Fin k :=
  ⟨if i.1 < r.1 then r.1 - i.1 - 1 else k + r.1 - i.1, by
    have hr : r.1 < k + 1 := r.2
    have hi : i.1 < k + 1 := i.2
    have hne : r.1 ≠ i.1 := fun hval ↦ h (Fin.ext hval)
    split_ifs <;> omega⟩

/-- Cyclic predecessor `r - (j + 1)` in `Fin (k + 1)` for `j : Fin k`. -/
def cycPrev {k : ℕ} (r : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  ⟨if j.1 + 1 ≤ r.1 then r.1 - (j.1 + 1) else r.1 + k - j.1, by
    have hr : r.1 < k + 1 := r.2
    have hj : j.1 < k := j.2
    split_ifs <;> omega⟩

/-- Cyclic successor `i + (j + 1)` in `Fin (k + 1)` for `j : Fin k`. -/
def cycNext {k : ℕ} (i : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  ⟨if i.1 + j.1 + 1 < k + 1 then i.1 + j.1 + 1 else i.1 + j.1 - k, by
    have hi : i.1 < k + 1 := i.2
    have hj : j.1 < k := j.2
    split_ifs <;> omega⟩

/-- For every `j : Fin k`, the cyclic predecessor `cycPrev r j` is distinct from `r`. -/
theorem cycPrev_ne {k : ℕ} (r : Fin (k + 1)) (j : Fin k) : cycPrev r j ≠ r := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [cycPrev] at hval
  have hr : r.1 < k + 1 := r.2
  have hj : j.1 < k := j.2
  split_ifs at hval <;> omega

/-- For every `j : Fin k`, the cyclic successor `cycNext i j` is distinct from `i`. -/
theorem cycNext_ne {k : ℕ} (i : Fin (k + 1)) (j : Fin k) : cycNext i j ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [cycNext] at hval
  have hi : i.1 < k + 1 := i.2
  have hj : j.1 < k := j.2
  split_ifs at hval <;> omega

@[simp]
theorem cycDiffIdx_cycPrev {k : ℕ} (r : Fin (k + 1)) (j : Fin k) :
    cycDiffIdx r (cycPrev r j) (cycPrev_ne r j).symm = j := by
  apply Fin.ext
  simp only [cycDiffIdx, cycPrev]
  have hr : r.1 < k + 1 := r.2
  have hj : j.1 < k := j.2
  split_ifs <;> omega

@[simp]
theorem cycPrev_cycDiffIdx {k : ℕ} {r i : Fin (k + 1)} (h : r ≠ i) :
    cycPrev r (cycDiffIdx r i h) = i := by
  apply Fin.ext
  simp only [cycPrev, cycDiffIdx]
  have hr : r.1 < k + 1 := r.2
  have hi : i.1 < k + 1 := i.2
  have hne : r.1 ≠ i.1 := fun hv ↦ h (Fin.ext hv)
  split_ifs <;> omega

@[simp]
theorem cycDiffIdx_cycNext {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    cycDiffIdx (cycNext i j) i (cycNext_ne i j) = j := by
  apply Fin.ext
  simp only [cycDiffIdx, cycNext]
  have hi : i.1 < k + 1 := i.2
  have hj : j.1 < k := j.2
  split_ifs <;> omega

@[simp]
theorem cycNext_cycDiffIdx {k : ℕ} {r i : Fin (k + 1)} (h : r ≠ i) :
    cycNext i (cycDiffIdx r i h) = r := by
  apply Fin.ext
  simp only [cycNext, cycDiffIdx]
  have hr : r.1 < k + 1 := r.2
  have hi : i.1 < k + 1 := i.2
  have hne : r.1 ≠ i.1 := fun hv ↦ h (Fin.ext hv)
  split_ifs <;> omega

/-- The `i`-th cyclic block generator vector built from `a : Fin k → Fin n → F`: its `r`-th block
is `0` when `r = i`, and `a (cycDiffIdx r i h)` otherwise. -/
def nextGenVec {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (i : Fin (k + 1)) : Fin ((k + 1) * n) → F :=
  blockVec fun r ↦ if h : r = i then 0 else a (cycDiffIdx r i h)

/-- Definitional formula for `nextGenVec`. -/
theorem nextGenVec_def {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (i : Fin (k + 1)) :
    nextGenVec a i = blockVec fun r ↦ if h : r = i then 0 else a (cycDiffIdx r i h) := by
  unfold nextGenVec
  rfl

@[simp]
theorem blockSlice_nextGenVec_self {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (i : Fin (k + 1)) :
    blockSlice (nextGenVec a i) i = 0 := by
  rw [nextGenVec_def, blockSlice_blockVec]
  simp

@[simp]
theorem blockSlice_nextGenVec_ne {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) {r i : Fin (k + 1)} (h : r ≠ i) :
    blockSlice (nextGenVec a i) r = a (cycDiffIdx r i h) := by
  rw [nextGenVec_def, blockSlice_blockVec]
  simp [h]

@[simp]
theorem blockSlice_nextGenVec_cycNext {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (i : Fin (k + 1)) (j : Fin k) :
    blockSlice (nextGenVec a i) (cycNext i j) = a j := by
  rw [blockSlice_nextGenVec_ne a (cycNext_ne i j), cycDiffIdx_cycNext]

@[simp]
theorem blockSlice_nextGenVec_cycPrev {F : Type*} [Zero F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (r : Fin (k + 1)) (j : Fin k) :
    blockSlice (nextGenVec a (cycPrev r j)) r = a j := by
  rw [blockSlice_nextGenVec_ne a (cycPrev_ne r j).symm, cycDiffIdx_cycPrev]

/-- The `r`-th block of any linear combination `∑ i, c i • nextGenVec a i` equals
`∑ j, c (cycPrev r j) • a j`. -/
theorem blockSlice_sum_smul_nextGenVec {F : Type*} [Semiring F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (c : Fin (k + 1) → F) (r : Fin (k + 1)) :
    blockSlice (∑ i : Fin (k + 1), c i • nextGenVec a i) r =
      ∑ j : Fin k, c (cycPrev r j) • a j := by
  rw [blockSlice_sum]
  simp_rw [blockSlice_smul]
  have hsplit :
      (∑ i : Fin (k + 1), c i • blockSlice (nextGenVec a i) r) =
        c r • blockSlice (nextGenVec a r) r +
          ∑ i ∈ Finset.univ.erase r, c i • blockSlice (nextGenVec a i) r :=
    (Finset.add_sum_erase Finset.univ (fun i ↦ c i • blockSlice (nextGenVec a i) r)
      (Finset.mem_univ r)).symm
  rw [hsplit, blockSlice_nextGenVec_self, smul_zero, zero_add]
  refine Finset.sum_bij (fun i hi ↦ cycDiffIdx r i (Finset.ne_of_mem_erase hi).symm)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := cycPrev_cycDiffIdx (Finset.ne_of_mem_erase hi₁).symm
    have h2 := cycPrev_cycDiffIdx (Finset.ne_of_mem_erase hi₂).symm
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro j _
    exact ⟨cycPrev r j, Finset.mem_erase.mpr ⟨cycPrev_ne r j, Finset.mem_univ _⟩,
      cycDiffIdx_cycPrev r j⟩
  · intro i hi
    have hne : r ≠ i := (Finset.ne_of_mem_erase hi).symm
    rw [blockSlice_nextGenVec_ne a hne, cycPrev_cycDiffIdx hne]

/-- The Hamming weight of each generator `nextGenVec a i` is `∑ j, hammingNorm (a j)`. -/
@[simp]
theorem hammingNorm_nextGenVec {F : Type*} [Zero F] [DecidableEq F] {n k : ℕ}
    (a : Fin k → (Fin n → F)) (i : Fin (k + 1)) :
    hammingNorm (nextGenVec a i) = ∑ j : Fin k, hammingNorm (a j) := by
  rw [hammingNorm_blockSlice_sum (nextGenVec a i)]
  have hsplit :
      (∑ r : Fin (k + 1), hammingNorm (blockSlice (nextGenVec a i) r)) =
        hammingNorm (blockSlice (nextGenVec a i) i) +
          ∑ r ∈ Finset.univ.erase i, hammingNorm (blockSlice (nextGenVec a i) r) :=
    (Finset.add_sum_erase Finset.univ (fun r ↦ hammingNorm (blockSlice (nextGenVec a i) r))
      (Finset.mem_univ i)).symm
  rw [hsplit, blockSlice_nextGenVec_self, hammingNorm_zero, zero_add]
  refine Finset.sum_bij (fun r hr ↦ cycDiffIdx r i (Finset.ne_of_mem_erase hr))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 := cycNext_cycDiffIdx (Finset.ne_of_mem_erase hr₁)
    have h2 := cycNext_cycDiffIdx (Finset.ne_of_mem_erase hr₂)
    rw [heq] at h1
    exact h1.symm.trans h2
  · intro j _
    exact ⟨cycNext i j, Finset.mem_erase.mpr ⟨cycNext_ne i j, Finset.mem_univ _⟩,
      cycDiffIdx_cycNext i j⟩
  · intro r hr
    rw [blockSlice_nextGenVec_ne a (Finset.ne_of_mem_erase hr)]

/-- The cyclic block generating sequence `(a'_1, ..., a'_{k+1})` attached to an ordered basis `B`
of a linear code `C : LinearCode F (Fin n)`. -/
noncomputable def nextBasisVecs {F : Type*} [Field F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) : Fin (k + 1) → (Fin ((k + 1) * n) → F) :=
  nextGenVec fun j ↦ (B j : Fin n → F)

/-- Definitional formula for `nextBasisVecs`. -/
theorem nextBasisVecs_def {F : Type*} [Field F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) :
    nextBasisVecs B = nextGenVec fun j ↦ (B j : Fin n → F) := by
  unfold nextBasisVecs
  rfl

/-- The cyclic block output linear code in `F^{(k+1)n}` spanned by `nextBasisVecs B`. -/
noncomputable def nextCode {F : Type*} [Field F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) : LinearCode F (Fin ((k + 1) * n)) :=
  Submodule.span F (Set.range (nextBasisVecs B))

/-- Definitional formula for `nextCode`. -/
theorem nextCode_def {F : Type*} [Field F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) :
    nextCode B = Submodule.span F (Set.range (nextBasisVecs B)) := by
  unfold nextCode
  rfl

end Construction

end Papers.arxiv_2110_01277
