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

public import Papers.arxiv_2110_01277.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Parameters and Recursive Iteration of the Bounded Code Construction

This module formalizes the linear independence, dimension, minimum distance, and $u$-boundedness
properties of one step and recursive iterations of the cyclic block code construction, together
with the `s`-fold direct sum and diagonal repetition constructions preserving `rateTimesDist`.

## Main declarations

* `Papers.arxiv_2110_01277.not_isUBounded_of_fin_one`: no 1-dimensional code is $u$-bounded.
* `Papers.arxiv_2110_01277.linearIndependent_nextBasisVecs`,
  `Papers.arxiv_2110_01277.nextBasis`, `Papers.arxiv_2110_01277.finrank_nextCode`,
  `Papers.arxiv_2110_01277.le_hammingMinDist_nextCode`,
  `Papers.arxiv_2110_01277.hammingMinDist_nextCode_of_isUBounded`, and
  `Papers.arxiv_2110_01277.isUBounded_nextCode_iff`: parameters and $u$-boundedness criterion for
  `nextCode B`.
* `Papers.arxiv_2110_01277.iterLen`, `Papers.arxiv_2110_01277.iterCode`,
  `Papers.arxiv_2110_01277.iterBasis`, `Papers.arxiv_2110_01277.iterCode_one`, and
  `Papers.arxiv_2110_01277.iterBasis_one`: recursive applications of the construction.
* `Papers.arxiv_2110_01277.finrank_iterCode`,
  `Papers.arxiv_2110_01277.le_hammingMinDist_iterCode`,
  `Papers.arxiv_2110_01277.hammingMinDist_iterCode_of_isUBounded`,
  `Papers.arxiv_2110_01277.isUBounded_iterCode_iff`,
  `Papers.arxiv_2110_01277.rateTimesDist_iterCode_eq_mul_div`, and
  `Papers.arxiv_2110_01277.rateTimesDist_iterCode`: parameters, $u$-boundedness equivalence, and
  `rateTimesDist` growth for `iterCode`.
* `Papers.arxiv_2110_01277.directSumPow` and `Papers.arxiv_2110_01277.diagRepCode`: `s`-fold
  direct-sum and diagonal repetition codes preserving `rateTimesDist`.

## Source correspondence

* Section 1 (`main.tex:194-198`, `arXiv:2110.01277v1`): `directSumPow`, `diagRepCode`, and their
  `rateTimesDist` invariance.
* Section 3.1, `Proposition \ref{propadm}` (`main.tex:320-365`, `arXiv:2110.01277v1`):
  `nextBasis`, `finrank_nextCode`, `le_hammingMinDist_nextCode`,
  `hammingMinDist_nextCode_of_isUBounded`, `isUBounded_nextCode_iff`.
* Section 3.2, `Definition \ref{defadm2}` (`main.tex:372-382`, `arXiv:2110.01277v1`): `iterLen`,
  `iterCode`, `iterBasis`, `iterCode_one`, `iterBasis_one`.
* Section 3.2, `Proposition \ref{propadm2}` and Remark (`main.tex:387-428`, `arXiv:2110.01277v1`):
  `finrank_iterCode`, `le_hammingMinDist_iterCode`, `hammingMinDist_iterCode_of_isUBounded`,
  `isUBounded_iterCode_iff`, `rateTimesDist_iterCode_eq_mul_div`, `rateTimesDist_iterCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01277

open TauCeti

private lemma toAddSubgroup_ne_bot {F ι : Type*} [Ring F] {C : LinearCode F ι}
    (hC : C ≠ ⊥) : C.toAddSubgroup ≠ ⊥ := by
  intro h
  apply hC
  ext x
  have hx : x ∈ C.toAddSubgroup ↔ x ∈ (⊥ : AddSubgroup (ι → F)) := by rw [h]
  simpa using hx

section OneStep

variable {F : Type*} [Field F]

/-- No 1-dimensional linear code is `u`-bounded relative to a `Fin 1`-indexed basis, since the
single basis vector equals the sum of basis vectors (`u = d`) while `2 * d ≤ u` requires `u = 0`. -/
theorem not_isUBounded_of_fin_one [DecidableEq F] {n u : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin 1) F C) : ¬ IsUBounded u C B := by
  intro hu
  have h1 := hu.weight_basis 0
  have h2 := hu.weight_sum
  rw [Fin.sum_univ_one, h1] at h2
  have h3 := (rat_bounded_ineq_iff le_rfl).mp hu.bound
  rw [← h2] at h3
  have hu_pos := hu.u_pos
  omega

/-- When `1 ≤ k`, the cyclic block generating vectors `nextBasisVecs B` are linearly independent
over `F`. -/
theorem linearIndependent_nextBasisVecs {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    LinearIndependent F (nextBasisVecs B) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  let j₀ : Fin k := ⟨0, hk⟩
  let r : Fin (k + 1) := cycNext i j₀
  have hr := congrArg (blockSlice · r) hsum
  rw [blockSlice_zero, nextBasisVecs_def, blockSlice_sum_smul_nextGenVec] at hr
  have hli : LinearIndependent F (fun j : Fin k ↦ (B j : Fin n → F)) :=
    B.linearIndependent_coe_basis
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j ↦ c (cycPrev r j)) hr j₀
  have hidx : cycPrev r j₀ = i := by
    have h := cycPrev_cycDiffIdx (cycNext_ne i j₀)
    rwa [cycDiffIdx_cycNext] at h
  simpa [hidx] using hcoeff

/-- The ordered basis of `nextCode B` formed by `nextBasisVecs B` when `1 ≤ k`. -/
noncomputable def nextBasis {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    Module.Basis (Fin (k + 1)) F (nextCode B) :=
  (Module.Basis.span (linearIndependent_nextBasisVecs B hk)).map
    (LinearEquiv.ofEq _ _ (nextCode_def B).symm)

/-- The `i`-th vector of `nextBasis B hk` is `nextBasisVecs B i`. -/
@[simp]
theorem coe_nextBasis_apply {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : Fin (k + 1)) :
    ((nextBasis B hk i : nextCode B) : Fin ((k + 1) * n) → F) = nextBasisVecs B i := by
  simp [nextBasis]

/-- When `1 ≤ k`, `dim(nextCode B) = k + 1`. -/
theorem finrank_nextCode {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    Module.finrank F (nextCode B) = k + 1 := by
  rw [Module.finrank_eq_card_basis (nextBasis B hk), Fintype.card_fin]

/-- When `1 ≤ k`, `nextCode B` is nonzero. -/
theorem nextCode_ne_bot {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    nextCode B ≠ ⊥ := by
  intro hbot
  have hdim := finrank_nextCode B hk
  rw [hbot, finrank_bot] at hdim
  omega

/-- When `1 ≤ k`, the ambient code `C` is nonzero (since `B` has `k ≥ 1` basis elements). -/
theorem ne_bot_of_basis {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    C ≠ ⊥ := by
  intro hbot
  have hdim : Module.finrank F C = k := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rw [hbot, finrank_bot] at hdim
  omega

/-- When `1 ≤ k`, the ambient code length satisfies `1 ≤ n`. -/
theorem one_le_len_of_basis {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    1 ≤ n := by
  have hle : Module.finrank F C ≤ Fintype.card (Fin n) :=
    (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)
  have hdim : Module.finrank F C = k := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rw [Fintype.card_fin, hdim] at hle
  omega

/-- Every block slice of a codeword `w ∈ nextCode B` lies in `C`. -/
theorem blockSlice_mem_of_mem_nextCode {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) {w : Fin ((k + 1) * n) → F} (hw : w ∈ nextCode B)
    (r : Fin (k + 1)) :
    blockSlice w r ∈ C := by
  rw [nextCode_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [nextBasisVecs_def, blockSlice_sum_smul_nextGenVec]
  exact Submodule.sum_mem C fun j _ ↦ Submodule.smul_mem C _ (B j).2

private lemma hammingNorm_smul_ne_zero [DecidableEq F] {m : ℕ} {a : F} (ha : a ≠ 0)
    (v : Fin m → F) :
    hammingNorm (a • v) = hammingNorm v := by
  simp only [hammingNorm, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ha, false_or]

/-- If a nonzero codeword `w ∈ nextCode B` has a zero block slice `blockSlice w r = 0`, then
`hammingNorm w = ∑ j : Fin k, hammingNorm (B j : Fin n → F)`. -/
theorem hammingNorm_of_blockSlice_eq_zero [DecidableEq F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) {w : Fin ((k + 1) * n) → F} (hw : w ∈ nextCode B)
    (hw0 : w ≠ 0) {r : Fin (k + 1)} (hwr : blockSlice w r = 0) :
    hammingNorm w = ∑ j : Fin k, hammingNorm (B j : Fin n → F) := by
  rw [nextCode_def, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [nextBasisVecs_def, blockSlice_sum_smul_nextGenVec] at hwr
  have hli : LinearIndependent F (fun j : Fin k ↦ (B j : Fin n → F)) :=
    B.linearIndependent_coe_basis
  have hcj : ∀ j : Fin k, c (cycPrev r j) = 0 := Fintype.linearIndependent_iff.mp hli _ hwr
  have hci : ∀ i : Fin (k + 1), i ≠ r → c i = 0 := by
    intro i hir
    rw [← cycPrev_cycDiffIdx hir.symm]
    exact hcj _
  have hsingle : (∑ i : Fin (k + 1), c i • nextBasisVecs B i) = c r • nextBasisVecs B r :=
    Finset.sum_eq_single r (fun i _ hir ↦ by rw [hci i hir, zero_smul])
      (fun hr ↦ absurd (Finset.mem_univ r) hr)
  have hcr : c r ≠ 0 := by
    intro hzero
    apply hw0
    rw [hsingle, hzero, zero_smul]
  rw [hsingle, hammingNorm_smul_ne_zero hcr, nextBasisVecs_def, hammingNorm_nextGenVec]

/-- When `1 ≤ k`, the minimum Hamming distance of `nextCode B` is at least `k * d(C)`. -/
theorem le_hammingMinDist_nextCode [DecidableEq F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    k * Set.hammingMinDist (C : Set (Fin n → F)) ≤
      Set.hammingMinDist (nextCode B : Set (Fin ((k + 1) * n) → F)) := by
  rw [← Submodule.coe_toAddSubgroup (nextCode B),
    Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot (nextCode_ne_bot B hk))]
  intro w hw hw0
  have hw' : w ∈ nextCode B := hw
  by_cases hzero : ∃ r : Fin (k + 1), blockSlice w r = 0
  · obtain ⟨r, hr⟩ := hzero
    rw [hammingNorm_of_blockSlice_eq_zero B hw' hw0 hr]
    have hge : ∀ j : Fin k,
        Set.hammingMinDist (C : Set (Fin n → F)) ≤ hammingNorm (B j : Fin n → F) := by
      intro j
      refine Set.hammingMinDist_le_hammingNorm C.zero_mem (B j).2 ?_
      intro hBj
      exact (B.ne_zero j) (Subtype.ext hBj)
    calc
      k * Set.hammingMinDist (C : Set (Fin n → F))
        = ∑ _j : Fin k, Set.hammingMinDist (C : Set (Fin n → F)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin k, hammingNorm (B j : Fin n → F) := Finset.sum_le_sum fun j _ ↦ hge j
  · push Not at hzero
    rw [hammingNorm_blockSlice_sum]
    have hge : ∀ r : Fin (k + 1),
        Set.hammingMinDist (C : Set (Fin n → F)) ≤ hammingNorm (blockSlice w r) :=
      fun r ↦ Set.hammingMinDist_le_hammingNorm C.zero_mem
        (blockSlice_mem_of_mem_nextCode B hw' r) (hzero r)
    calc
      k * Set.hammingMinDist (C : Set (Fin n → F))
        ≤ (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) :=
            Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = ∑ _r : Fin (k + 1), Set.hammingMinDist (C : Set (Fin n → F)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ r : Fin (k + 1), hammingNorm (blockSlice w r) :=
            Finset.sum_le_sum fun r _ ↦ hge r

/-- If `C` is `u`-bounded relative to `B`, then `d(nextCode B) = (k + 1) * d(C)`. -/
theorem hammingMinDist_nextCode_of_isUBounded [DecidableEq F] {n k u : ℕ}
    {C : LinearCode F (Fin n)} {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) :
    Set.hammingMinDist (nextCode B : Set (Fin ((k + 1) * n) → F)) =
      (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) := by
  have hk : 1 ≤ k := hu.k_pos
  have hbound : (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) ≤ k * u :=
    (rat_bounded_ineq_iff hk).mp hu.bound
  apply le_antisymm
  · let w₀ : Fin ((k + 1) * n) → F := ∑ i : Fin (k + 1), nextBasisVecs B i
    have hw₀_mem : w₀ ∈ nextCode B := by
      rw [nextCode_def]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
    have hw₀_block : ∀ r : Fin (k + 1), blockSlice w₀ r = ∑ j : Fin k, (B j : Fin n → F) := by
      intro r
      have h1 : w₀ = ∑ i : Fin (k + 1), (1 : F) • nextBasisVecs B i := by
        simp [w₀]
      rw [h1, nextBasisVecs_def, blockSlice_sum_smul_nextGenVec]
      simp
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have hsum0 : (∑ j : Fin k, (B j : Fin n → F)) = 0 := by
        have := congrArg (blockSlice · (0 : Fin (k + 1))) h0
        rwa [hw₀_block 0, blockSlice_zero] at this
      have hli : LinearIndependent F (fun j : Fin k ↦ (B j : Fin n → F)) :=
        B.linearIndependent_coe_basis
      have hone := Fintype.linearIndependent_iff.mp hli (fun _ ↦ (1 : F))
        (by simpa using hsum0) ⟨0, hk⟩
      exact one_ne_zero hone
    have hw₀_norm : hammingNorm w₀ = (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) := by
      rw [hammingNorm_blockSlice_sum]
      simp_rw [hw₀_block, hu.weight_sum]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← hw₀_norm]
    exact Set.hammingMinDist_le_hammingNorm (nextCode B).zero_mem hw₀_mem hw₀_ne
  · rw [← Submodule.coe_toAddSubgroup (nextCode B),
      Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot (nextCode_ne_bot B hk))]
    intro w hw hw0
    have hw' : w ∈ nextCode B := hw
    by_cases hzero : ∃ r : Fin (k + 1), blockSlice w r = 0
    · obtain ⟨r, hr⟩ := hzero
      rw [hammingNorm_of_blockSlice_eq_zero B hw' hw0 hr]
      simp_rw [hu.weight_basis]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact hbound
    · push Not at hzero
      rw [hammingNorm_blockSlice_sum]
      have hge : ∀ r : Fin (k + 1),
          Set.hammingMinDist (C : Set (Fin n → F)) ≤ hammingNorm (blockSlice w r) :=
        fun r ↦ Set.hammingMinDist_le_hammingNorm C.zero_mem
          (blockSlice_mem_of_mem_nextCode B hw' r) (hzero r)
      calc
        (k + 1) * Set.hammingMinDist (C : Set (Fin n → F))
          = ∑ _r : Fin (k + 1), Set.hammingMinDist (C : Set (Fin n → F)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ r : Fin (k + 1), hammingNorm (blockSlice w r) :=
              Finset.sum_le_sum fun r _ ↦ hge r

/-- If `C` is `u`-bounded relative to `B`, then `nextCode B` is `(k * u)`-bounded relative to
`nextBasis B` if and only if `u ≥ d(C) * (1 + 2 * k⁻¹)`. -/
theorem isUBounded_nextCode_iff [DecidableEq F] {n k u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) :
    IsUBounded (k * u) (nextCode B) (nextBasis B hu.k_pos) ↔
      (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + 2 * (k : ℚ)⁻¹) ≤ u := by
  have hk : 1 ≤ k := hu.k_pos
  have hu1 : 1 ≤ u := hu.u_pos
  have hd_eq : Set.hammingMinDist (nextCode B : Set (Fin ((k + 1) * n) → F)) =
      (k + 1) * Set.hammingMinDist (C : Set (Fin n → F)) :=
    hammingMinDist_nextCode_of_isUBounded hu
  have hku_pos : 1 ≤ k * u := Nat.mul_pos hk hu1
  have hk1_pos : 1 ≤ k + 1 := Nat.succ_pos k
  have hwb : ∀ i : Fin (k + 1), hammingNorm ((nextBasis B hk i : nextCode B) :
      Fin ((k + 1) * n) → F) = k * u := by
    intro i
    rw [coe_nextBasis_apply, nextBasisVecs_def, hammingNorm_nextGenVec]
    simp_rw [hu.weight_basis]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hws : hammingNorm (∑ i : Fin (k + 1), ((nextBasis B hk i : nextCode B) :
      Fin ((k + 1) * n) → F)) =
      Set.hammingMinDist (nextCode B : Set (Fin ((k + 1) * n) → F)) := by
    have hsum : (∑ i : Fin (k + 1), ((nextBasis B hk i : nextCode B) :
        Fin ((k + 1) * n) → F)) = ∑ i : Fin (k + 1), (1 : F) • nextBasisVecs B i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coe_nextBasis_apply, one_smul]
    rw [hammingNorm_blockSlice_sum, hsum]
    simp_rw [nextBasisVecs_def, blockSlice_sum_smul_nextGenVec, one_smul, hu.weight_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd_eq]
  rw [isUBounded_iff_nat]
  simp only [hku_pos, hk1_pos, hwb, hws, hd_eq, true_and, forall_const]
  have hnat_eq : (k + 1 + 1) * ((k + 1) * Set.hammingMinDist (C : Set (Fin n → F))) ≤
      (k + 1) * (k * u) ↔ (k + 2) * Set.hammingMinDist (C : Set (Fin n → F)) ≤ k * u := by
    have hk1 : 0 < k + 1 := Nat.succ_pos k
    have h1 : (k + 1 + 1) * ((k + 1) * Set.hammingMinDist (C : Set (Fin n → F))) =
        (k + 1) * ((k + 2) * Set.hammingMinDist (C : Set (Fin n → F))) := by ring
    rw [h1]
    exact Nat.mul_le_mul_left_iff hk1
  rw [hnat_eq]
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hrat : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + 2 * (k : ℚ)⁻¹) =
      ((k + 2 : ℕ) * Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) / (k : ℚ) := by
    field_simp
    push_cast
    ring
  rw [hrat, div_le_iff₀ hk_pos]
  norm_cast
  rw [mul_comm (u : ℕ) k]

end OneStep

section RecursiveIteration

variable {F : Type*} [Field F]

/-- Recursive code length `n_i = n * ∏_{j=1}^i (k + j)` for iterated cyclic block codes. -/
@[expose]
def iterLen (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => (k + i + 1) * iterLen n k i

@[simp]
theorem iterLen_zero (n k : ℕ) : iterLen n k 0 = n :=
  rfl

@[simp]
theorem iterLen_succ (n k i : ℕ) : iterLen n k (i + 1) = (k + i + 1) * iterLen n k i :=
  rfl

/-- Closed product formula `iterLen n k i = n * ∏ j ∈ Finset.Icc 1 i, (k + j)`. -/
theorem iterLen_eq_prod (n k i : ℕ) :
    iterLen n k i = n * ∏ j ∈ Finset.Icc 1 i, (k + j) := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [iterLen_succ, ih, Finset.prod_Icc_succ_top (by omega)]
    ring

/-- Auxiliary dependent recursion bundling the `i`-th iterated code and its ordered basis. -/
@[expose]
noncomputable def iterState {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    (i : ℕ) → Σ D : LinearCode F (Fin (iterLen n k i)), Module.Basis (Fin (k + i)) F D
  | 0 => ⟨C, B⟩
  | i + 1 =>
      let prev := iterState B hk i
      ⟨nextCode prev.2, nextBasis prev.2 (by omega)⟩

/-- The `i`-th iterated cyclic block code (returning `C` at `i = 0`, `nextCode B` at `i = 1`, and
`nextCode (iterBasis B hk (i - 1))` for `i ≥ 2`). -/
@[expose]
noncomputable def iterCode {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    LinearCode F (Fin (iterLen n k i)) :=
  (iterState B hk i).1

/-- The ordered basis of `iterCode B hk i`. -/
@[expose]
noncomputable def iterBasis {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    Module.Basis (Fin (k + i)) F (iterCode B hk i) :=
  (iterState B hk i).2

@[simp]
theorem iterCode_zero {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    iterCode B hk 0 = C :=
  rfl

/-- At `i = 1`, `iterCode B hk 1` equals `nextCode B`. -/
theorem iterCode_one {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    iterCode B hk 1 = nextCode B :=
  rfl

/-- At `i = 1`, `iterBasis B hk 1` equals `nextBasis B hk`. -/
theorem iterBasis_one {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) :
    iterBasis B hk 1 = nextBasis B hk :=
  rfl

/-- Recursive step `iterCode B hk (i + 1) = nextCode (iterBasis B hk i)`. -/
theorem iterCode_succ {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    iterCode B hk (i + 1) = nextCode (iterBasis B hk i) :=
  rfl

/-- Recursive step `iterBasis B hk (i + 1) = nextBasis (iterBasis B hk i) _`. -/
theorem iterBasis_succ {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    iterBasis B hk (i + 1) = nextBasis (iterBasis B hk i) (by omega) :=
  rfl

/-- The `i`-th iterated code `iterCode B hk i` has dimension `k + i`. -/
theorem finrank_iterCode {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    Module.finrank F (iterCode B hk i) = k + i := by
  rw [Module.finrank_eq_card_basis (iterBasis B hk i), Fintype.card_fin]

/-- Minimum distance lower bound `d(iterCode B hk i) ≥ d(C) * ∏_{j=1}^i (k + j - 1)`. -/
theorem le_hammingMinDist_iterCode [DecidableEq F] {n k : ℕ} {C : LinearCode F (Fin n)}
    (B : Module.Basis (Fin k) F C) (hk : 1 ≤ k) (i : ℕ) :
    Set.hammingMinDist (C : Set (Fin n → F)) * ∏ j ∈ Finset.Icc 1 i, (k + j - 1) ≤
      Set.hammingMinDist (iterCode B hk i : Set (Fin (iterLen n k i) → F)) := by
  induction i with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [iterCode_zero, hIcc, Finset.prod_empty, mul_one]
    exact le_rfl
  | succ m ih =>
    rw [iterCode_succ, Finset.prod_Icc_succ_top (by omega)]
    have hstep := le_hammingMinDist_nextCode (iterBasis B hk m) (by omega)
    have hmul : Set.hammingMinDist (C : Set (Fin n → F)) *
        ((∏ j ∈ Finset.Icc 1 m, (k + j - 1)) * (k + (m + 1) - 1)) =
        (k + m) * (Set.hammingMinDist (C : Set (Fin n → F)) *
          ∏ j ∈ Finset.Icc 1 m, (k + j - 1)) := by
      have : k + (m + 1) - 1 = k + m := by omega
      rw [this]
      ring
    rw [hmul]
    exact (Nat.mul_le_mul_left (k + m) ih).trans hstep

private lemma cast_prod_Icc_pred_mul (k m : ℕ) :
    ((k + m : ℕ) : ℚ) * (∏ j ∈ Finset.Icc 1 m, ((k + j - 1 : ℕ) : ℚ)) =
      (k : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      show k + (t + 1) - 1 = k + t by omega]
    calc
      ((k + (t + 1) : ℕ) : ℚ) *
          ((∏ j ∈ Finset.Icc 1 t, ((k + j - 1 : ℕ) : ℚ)) * ((k + t : ℕ) : ℚ)) =
          (((k + t : ℕ) : ℚ) * (∏ j ∈ Finset.Icc 1 t, ((k + j - 1 : ℕ) : ℚ))) *
            ((k + (t + 1) : ℕ) : ℚ) := by ring
      _ = ((k : ℚ) * ∏ j ∈ Finset.Icc 1 t, ((k + j : ℕ) : ℚ)) *
            ((k + (t + 1) : ℕ) : ℚ) := by rw [ih]
      _ = (k : ℚ) * ((∏ j ∈ Finset.Icc 1 t, ((k + j : ℕ) : ℚ)) *
            ((k + (t + 1) : ℕ) : ℚ)) := by ring

/-- Combined exact minimum distance `d_i = d(C) * ∏_{j=1}^i (k + j)` and `u_i`-boundedness
equivalence for `iterCode B hu.k_pos i` when `u ≥ d(C) * (1 + i * k⁻¹)`. -/
theorem iterCode_bounded_and_minDist [DecidableEq F] {n k u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) :
    ∀ i : ℕ,
      (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u →
        Set.hammingMinDist (iterCode B hu.k_pos i : Set (Fin (iterLen n k i) → F)) =
          Set.hammingMinDist (C : Set (Fin n → F)) * ∏ j ∈ Finset.Icc 1 i, (k + j) ∧
        (IsUBounded (u * ∏ j ∈ Finset.Icc 1 i, (k + j - 1))
          (iterCode B hu.k_pos i) (iterBasis B hu.k_pos i) ↔
          (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
            (1 + ((i + 1 : ℕ) : ℚ) * (k : ℚ)⁻¹) ≤ u) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [hIcc, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
    simp only [zero_add, Nat.cast_one, one_mul]
    exact ⟨rfl, iff_of_true hu hu.bound⟩
  | succ m ih =>
    intro hm1
    have hk : 1 ≤ k := hu.k_pos
    have hm_le : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
        (1 + (m : ℚ) * (k : ℚ)⁻¹) ≤ u := by
      refine le_trans ?_ hm1
      have hinc : (m : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by norm_cast; omega
      gcongr
    obtain ⟨hd_prev, hiff_prev⟩ := ih hm_le
    have hbdd_prev : IsUBounded (u * ∏ j ∈ Finset.Icc 1 m, (k + j - 1))
        (iterCode B hk m) (iterBasis B hk m) :=
      hiff_prev.mpr hm1
    have hd_succ :
        Set.hammingMinDist (iterCode B hk (m + 1) : Set (Fin (iterLen n k (m + 1)) → F)) =
          Set.hammingMinDist (C : Set (Fin n → F)) *
            ∏ j ∈ Finset.Icc 1 (m + 1), (k + j) := by
      have hnext := hammingMinDist_nextCode_of_isUBounded hbdd_prev
      rw [hd_prev] at hnext
      refine hnext.trans ?_
      rw [Finset.prod_Icc_succ_top (by omega)]
      ring
    refine ⟨hd_succ, ?_⟩
    have hstep := isUBounded_nextCode_iff hbdd_prev
    have hu_eq : (k + m) * (u * ∏ j ∈ Finset.Icc 1 m, (k + j - 1)) =
        u * ∏ j ∈ Finset.Icc 1 (m + 1), (k + j - 1) := by
      rw [Finset.prod_Icc_succ_top (by omega), show k + (m + 1) - 1 = k + m by omega]
      ring
    rw [← hu_eq]
    change IsUBounded ((k + m) * (u * ∏ j ∈ Finset.Icc 1 m, (k + j - 1)))
        (nextCode (iterBasis B hk m)) (nextBasis (iterBasis B hk m) hbdd_prev.k_pos) ↔ _
    rw [hstep, hd_prev]
    simp only [Nat.cast_mul, Nat.cast_prod]
    have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
    have hkm_pos : (0 : ℚ) < ((k + m : ℕ) : ℚ) := by norm_cast; omega
    have hprod_pos : (0 : ℚ) < ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ) :=
      Finset.prod_pos fun j _ ↦ by norm_cast; omega
    have hdenom_pos : (0 : ℚ) < (k : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ) :=
      mul_pos hk_pos hprod_pos
    have hmul_iff : ∀ a b : ℚ, a ≤ b ↔ ((k + m : ℕ) : ℚ) * a ≤ ((k + m : ℕ) : ℚ) * b :=
      fun a b ↦ (mul_le_mul_iff_of_pos_left hkm_pos).symm
    rw [hmul_iff]
    have hlhs_simp : ((k + m : ℕ) : ℚ) *
        (((Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
          ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ)) *
          (1 + 2 * ((k + m : ℕ) : ℚ)⁻¹)) =
        (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
          (∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ)) * (((k + m : ℕ) : ℚ) + 2) := by
      field_simp [hkm_pos.ne']
    have hrhs_simp : ((k + m : ℕ) : ℚ) *
        ((u : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((k + j - 1 : ℕ) : ℚ)) =
        (u : ℚ) * ((k : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ)) := by
      rw [mul_left_comm, cast_prod_Icc_pred_mul k m]
    have hfactor : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
        (∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ)) * (((k + m : ℕ) : ℚ) + 2) =
        (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
          (1 + ((m + 1 + 1 : ℕ) : ℚ) * (k : ℚ)⁻¹) *
          ((k : ℚ) * ∏ j ∈ Finset.Icc 1 m, ((k + j : ℕ) : ℚ)) := by
      field_simp [hk_pos.ne']
      push_cast
      ring
    rw [hlhs_simp, hrhs_simp, hfactor]
    exact mul_le_mul_iff_of_pos_right hdenom_pos

/-- Exact minimum distance `d(iterCode B hu.k_pos i) = d(C) * ∏_{j=1}^i (k + j)` when `C` is
`u`-bounded relative to `B` and `u ≥ d(C) * (1 + i * k⁻¹)`. -/
theorem hammingMinDist_iterCode_of_isUBounded [DecidableEq F] {n k u : ℕ}
    {C : LinearCode F (Fin n)} {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B)
    (i : ℕ)
    (hi : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u) :
    Set.hammingMinDist (iterCode B hu.k_pos i : Set (Fin (iterLen n k i) → F)) =
      Set.hammingMinDist (C : Set (Fin n → F)) * ∏ j ∈ Finset.Icc 1 i, (k + j) :=
  (iterCode_bounded_and_minDist hu i hi).1

/-- Criterion for `u_i`-boundedness of `iterCode B hu.k_pos i` relative to `iterBasis B hu.k_pos i`
when `C` is `u`-bounded relative to `B` and `u ≥ d(C) * (1 + i * k⁻¹)`. -/
theorem isUBounded_iterCode_iff [DecidableEq F] {n k u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) (i : ℕ)
    (hi : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u) :
    IsUBounded (u * ∏ j ∈ Finset.Icc 1 i, (k + j - 1))
      (iterCode B hu.k_pos i) (iterBasis B hu.k_pos i) ↔
      (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) *
        (1 + ((i + 1 : ℕ) : ℚ) * (k : ℚ)⁻¹) ≤ u :=
  (iterCode_bounded_and_minDist hu i hi).2

/-- Equivalence between `u ≥ d(1 + i * k⁻¹)` and `i ≤ k * (u * d⁻¹ - 1)` when `k, d ≥ 1`. -/
theorem rat_iter_cond_iff {k d u i : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (d : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u ↔
      (i : ℚ) ≤ (k : ℚ) * ((u : ℚ) * (d : ℚ)⁻¹ - 1) := by
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  constructor <;> intro h
  · have h' : (d : ℚ) + (i : ℚ) * (d : ℚ) / (k : ℚ) ≤ u := by
      linarith [show (d : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) =
        (d : ℚ) + (i : ℚ) * (d : ℚ) / (k : ℚ) by ring]
    rw [← sub_nonneg]
    have : (k : ℚ) * ((u : ℚ) * (d : ℚ)⁻¹ - 1) - (i : ℚ) =
        (k : ℚ) / (d : ℚ) * ((u : ℚ) - ((d : ℚ) + (i : ℚ) * (d : ℚ) / (k : ℚ))) := by
      field_simp
      ring
    rw [this]
    exact mul_nonneg (div_nonneg hk_pos.le hd_pos.le) (sub_nonneg.mpr h')
  · have : (u : ℚ) - (d : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) =
        (d : ℚ) / (k : ℚ) * ((k : ℚ) * ((u : ℚ) * (d : ℚ)⁻¹ - 1) - (i : ℚ)) := by
      field_simp
      ring
    rw [← sub_nonneg, this]
    exact mul_nonneg (div_nonneg hd_pos.le hk_pos.le) (sub_nonneg.mpr h)

/-- Closed formula `rateTimesDist (iterCode B hu.k_pos i) = (k + i) * d(C) / n` when
`u ≥ d(C) * (1 + i * k⁻¹)`. -/
theorem rateTimesDist_iterCode_eq_mul_div [DecidableEq F] {n k u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) (i : ℕ)
    (hi : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u) :
    rateTimesDist (iterCode B hu.k_pos i) =
      ((k + i : ℕ) : ℚ) * (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) / (n : ℚ) := by
  have hk : 1 ≤ k := hu.k_pos
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr (one_le_len_of_basis B hk)
  have hprod_ne : (∏ j ∈ Finset.Icc 1 i, ((k : ℚ) + (j : ℚ))) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun j _ ↦ by
      have : 0 < k + j := by omega
      exact_mod_cast this)
  rw [rateTimesDist_def, finrank_iterCode, hammingMinDist_iterCode_of_isUBounded hu i hi,
    Fintype.card_fin, iterLen_eq_prod]
  push_cast
  field_simp [hn_pos.ne', hprod_ne]

/-- Additive growth `rateTimesDist (iterCode B hu.k_pos i) = k * d(C) / n + i * d(C) / n` when
`u ≥ d(C) * (1 + i * k⁻¹)`. -/
theorem rateTimesDist_iterCode [DecidableEq F] {n k u : ℕ} {C : LinearCode F (Fin n)}
    {B : Module.Basis (Fin k) F C} (hu : IsUBounded u C B) (i : ℕ)
    (hi : (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) * (1 + (i : ℚ) * (k : ℚ)⁻¹) ≤ u) :
    rateTimesDist (iterCode B hu.k_pos i) =
      rateTimesDist C +
        (i : ℚ) * (Set.hammingMinDist (C : Set (Fin n → F)) : ℚ) / (n : ℚ) := by
  have hdimC : Module.finrank F C = k := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rw [rateTimesDist_iterCode_eq_mul_div hu i hi, rateTimesDist_def, Fintype.card_fin, hdimC]
  push_cast
  ring

end RecursiveIteration

section DirectSumAndRepetition

/-- The diagonal repetition linear embedding `u ↦ (u, ..., u)` from `Fin n → F` into
`Fin (s * n) → F`. -/
def diagRepMap (F : Type*) [Semiring F] (n s : ℕ) :
    (Fin n → F) →ₗ[F] (Fin (s * n) → F) where
  toFun u := blockVec fun _ : Fin s ↦ u
  map_add' u v := blockVec_add (fun _ : Fin s ↦ u) (fun _ : Fin s ↦ v)
  map_smul' c u := blockVec_smul c (fun _ : Fin s ↦ u)

@[simp]
theorem diagRepMap_apply {F : Type*} [Semiring F] {n s : ℕ} (u : Fin n → F) :
    diagRepMap F n s u = blockVec (fun _ : Fin s ↦ u) := by
  unfold diagRepMap
  rfl

variable {F : Type*} [Field F]

/-- The `s`-fold direct sum code `⊕_{j=1}^s C ≤ F^{s * n}`. -/
def directSumPow {n : ℕ} (C : LinearCode F (Fin n)) (s : ℕ) :
    LinearCode F (Fin (s * n)) where
  carrier := {w | ∀ r : Fin s, blockSlice w r ∈ C}
  zero_mem' r := by simp [C.zero_mem]
  add_mem' ha hb r := by simp [C.add_mem (ha r) (hb r)]
  smul_mem' c _ hx r := by simp [C.smul_mem c (hx r)]

@[simp]
theorem mem_directSumPow_iff {n : ℕ} {C : LinearCode F (Fin n)} {s : ℕ}
    {w : Fin (s * n) → F} :
    w ∈ directSumPow C s ↔ ∀ r : Fin s, blockSlice w r ∈ C :=
  Iff.rfl

/-- Linear equivalence identifying `directSumPow C s` with `Fin s → C`. -/
def directSumPowEquiv {n : ℕ} (C : LinearCode F (Fin n)) (s : ℕ) :
    directSumPow C s ≃ₗ[F] (Fin s → C) where
  toFun w r := ⟨blockSlice w.1 r, w.2 r⟩
  invFun v := ⟨blockVec (fun r ↦ (v r : Fin n → F)), fun r ↦ by simp⟩
  left_inv w := Subtype.ext (blockVec_blockSlice w.1)
  right_inv v := funext fun r ↦ Subtype.ext (blockSlice_blockVec _ r)
  map_add' w₁ w₂ := funext fun r ↦ Subtype.ext (blockSlice_add w₁.1 w₂.1 r)
  map_smul' c w := funext fun r ↦ Subtype.ext (blockSlice_smul c w.1 r)

/-- Dimension of `directSumPow C s` is `s * dim C`. -/
theorem finrank_directSumPow {n : ℕ} (C : LinearCode F (Fin n)) (s : ℕ) :
    Module.finrank F (directSumPow C s) = s * Module.finrank F C := by
  rw [(directSumPowEquiv C s).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Minimum distance of `directSumPow C s` equals `d(C)` when `C ≠ ⊥` and `1 ≤ s`. -/
theorem hammingMinDist_directSumPow [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : C ≠ ⊥) {s : ℕ} (hs : 1 ≤ s) :
    Set.hammingMinDist (directSumPow C s : Set (Fin (s * n) → F)) =
      Set.hammingMinDist (C : Set (Fin n → F)) := by
  obtain ⟨x, hxC, hx0, hxd⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hC)
  rw [Submodule.coe_toAddSubgroup] at hxd
  let w₀ : Fin (s * n) → F := blockVec fun r ↦ if r.1 = 0 then x else 0
  have hw₀_mem : w₀ ∈ directSumPow C s := by
    intro r
    rw [blockSlice_blockVec]
    split_ifs
    · exact hxC
    · exact C.zero_mem
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    apply hx0
    have := congrArg (blockSlice · ⟨0, hs⟩) h
    simpa [w₀] using this
  have hne : directSumPow C s ≠ ⊥ := fun h ↦ hw₀_ne (by simpa [h] using hw₀_mem)
  apply le_antisymm
  · have hnorm : hammingNorm w₀ = Set.hammingMinDist (C : Set (Fin n → F)) := by
      simp only [w₀, hammingNorm_blockVec]
      let z : Fin s := ⟨0, hs⟩
      have hsplit : (∑ r : Fin s, hammingNorm (if r.1 = 0 then x else 0)) =
          hammingNorm x + ∑ r ∈ Finset.univ.erase z,
            hammingNorm (if r.1 = 0 then x else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
        simp [z]
      rw [hsplit, hxd, Finset.sum_eq_zero, add_zero]
      intro r hr
      have hne0 : r.1 ≠ 0 := fun h ↦ (Finset.ne_of_mem_erase hr) (Fin.ext h)
      simp [hne0]
    rw [← hnorm]
    exact Set.hammingMinDist_le_hammingNorm (directSumPow C s).zero_mem hw₀_mem hw₀_ne
  · rw [← Submodule.coe_toAddSubgroup (directSumPow C s),
      Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hne)]
    intro w hw hw0
    have hw' : w ∈ directSumPow C s := hw
    have hex : ∃ r : Fin s, blockSlice w r ≠ 0 := by
      by_contra h
      push Not at h
      exact hw0 ((eq_zero_iff_forall_blockSlice w).mpr h)
    obtain ⟨r, hr⟩ := hex
    rw [hammingNorm_blockSlice_sum]
    have hle : Set.hammingMinDist (C : Set (Fin n → F)) ≤ hammingNorm (blockSlice w r) :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem (hw' r) hr
    exact hle.trans (Finset.single_le_sum (f := fun r ↦ hammingNorm (blockSlice w r))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))

/-- `rateTimesDist (directSumPow C s) = rateTimesDist C` when `C ≠ ⊥` and `1 ≤ s`. -/
theorem rateTimesDist_directSumPow [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : C ≠ ⊥) {s : ℕ} (hs : 1 ≤ s) :
    rateTimesDist (directSumPow C s) = rateTimesDist C := by
  have hs_pos : (0 : ℚ) < s := Nat.cast_pos.mpr hs
  rw [rateTimesDist_def, rateTimesDist_def, Fintype.card_fin, Fintype.card_fin,
    finrank_directSumPow, hammingMinDist_directSumPow hC hs]
  push_cast
  field_simp [hs_pos.ne']

/-- The `s`-fold diagonal repetition code `{(u, ..., u) | u ∈ C} ≤ F^{s * n}`. -/
def diagRepCode {n : ℕ} (C : LinearCode F (Fin n)) (s : ℕ) :
    LinearCode F (Fin (s * n)) :=
  Submodule.map (diagRepMap F n s) C

@[simp]
theorem mem_diagRepCode_iff {n : ℕ} {C : LinearCode F (Fin n)} {s : ℕ}
    {w : Fin (s * n) → F} :
    w ∈ diagRepCode C s ↔ ∃ u ∈ C, w = blockVec (fun _ : Fin s ↦ u) := by
  rw [diagRepCode, Submodule.mem_map]
  simp only [diagRepMap_apply, eq_comm]

/-- Linear equivalence identifying `C` with `diagRepCode C s` when `1 ≤ s`. -/
def diagRepCodeEquiv {n : ℕ} (C : LinearCode F (Fin n)) {s : ℕ} (hs : 1 ≤ s) :
    C ≃ₗ[F] diagRepCode C s where
  toFun u := ⟨blockVec (fun _ : Fin s ↦ u.1), mem_diagRepCode_iff.mpr ⟨u.1, u.2, rfl⟩⟩
  invFun w := ⟨blockSlice w.1 ⟨0, hs⟩, by
    obtain ⟨u, hu, heq⟩ := mem_diagRepCode_iff.mp w.2
    rw [heq, blockSlice_blockVec]
    exact hu⟩
  left_inv u := Subtype.ext (blockSlice_blockVec _ ⟨0, hs⟩)
  right_inv w := by
    apply Subtype.ext
    obtain ⟨u, _, heq⟩ := mem_diagRepCode_iff.mp w.2
    simp [heq]
  map_add' u₁ u₂ := Subtype.ext (blockVec_add (fun _ : Fin s ↦ u₁.1) (fun _ : Fin s ↦ u₂.1))
  map_smul' c u := Subtype.ext (blockVec_smul c (fun _ : Fin s ↦ u.1))

/-- Dimension of `diagRepCode C s` equals `dim C` for `1 ≤ s`. -/
theorem finrank_diagRepCode {n : ℕ} (C : LinearCode F (Fin n)) {s : ℕ} (hs : 1 ≤ s) :
    Module.finrank F (diagRepCode C s) = Module.finrank F C :=
  (diagRepCodeEquiv C hs).finrank_eq.symm

/-- Minimum distance of `diagRepCode C s` equals `s * d(C)` when `C ≠ ⊥` and `1 ≤ s`. -/
theorem hammingMinDist_diagRepCode [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : C ≠ ⊥) {s : ℕ} (hs : 1 ≤ s) :
    Set.hammingMinDist (diagRepCode C s : Set (Fin (s * n) → F)) =
      s * Set.hammingMinDist (C : Set (Fin n → F)) := by
  have hne : diagRepCode C s ≠ ⊥ := by
    intro h
    obtain ⟨x, hxC, hx0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left
      (toAddSubgroup_ne_bot hC)
    have hw : blockVec (fun _ : Fin s ↦ x) ∈ diagRepCode C s :=
      mem_diagRepCode_iff.mpr ⟨x, hxC, rfl⟩
    rw [h, Submodule.mem_bot] at hw
    have hx := congrArg (blockSlice · ⟨0, hs⟩) hw
    simp only [blockSlice_blockVec, blockSlice_zero] at hx
    exact hx0 hx
  obtain ⟨x, hxC, hx0, hxd⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (toAddSubgroup_ne_bot hC)
  rw [Submodule.coe_toAddSubgroup] at hxd
  let w₀ : Fin (s * n) → F := blockVec fun _ : Fin s ↦ x
  have hw₀_mem : w₀ ∈ diagRepCode C s := mem_diagRepCode_iff.mpr ⟨x, hxC, rfl⟩
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    have hx := congrArg (blockSlice · ⟨0, hs⟩) h
    simp only [w₀, blockSlice_blockVec, blockSlice_zero] at hx
    exact hx0 hx
  apply le_antisymm
  · have hnorm : hammingNorm w₀ = s * Set.hammingMinDist (C : Set (Fin n → F)) := by
      simp [w₀, hxd]
    rw [← hnorm]
    exact Set.hammingMinDist_le_hammingNorm (diagRepCode C s).zero_mem hw₀_mem hw₀_ne
  · rw [← Submodule.coe_toAddSubgroup (diagRepCode C s),
      Set.le_hammingMinDist_iff_hammingNorm (toAddSubgroup_ne_bot hne)]
    intro w hw hw0
    obtain ⟨u, huC, rfl⟩ := mem_diagRepCode_iff.mp hw
    have hu0 : u ≠ 0 := fun h ↦ hw0 (by subst h; exact blockVec_zero)
    simp only [hammingNorm_blockVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact Nat.mul_le_mul_left s (Set.hammingMinDist_le_hammingNorm C.zero_mem huC hu0)

/-- `rateTimesDist (diagRepCode C s) = rateTimesDist C` when `C ≠ ⊥` and `1 ≤ s`. -/
theorem rateTimesDist_diagRepCode [DecidableEq F] {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : C ≠ ⊥) {s : ℕ} (hs : 1 ≤ s) :
    rateTimesDist (diagRepCode C s) = rateTimesDist C := by
  have hs_pos : (0 : ℚ) < s := Nat.cast_pos.mpr hs
  rw [rateTimesDist_def, rateTimesDist_def, Fintype.card_fin, Fintype.card_fin,
    finrank_diagRepCode C hs, hammingMinDist_diagRepCode hC hs]
  push_cast
  field_simp [hs_pos.ne']

end DirectSumAndRepetition

end Papers.arxiv_2110_01277
