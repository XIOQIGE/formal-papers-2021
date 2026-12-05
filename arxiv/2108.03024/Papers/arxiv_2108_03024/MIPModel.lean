module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Sinnl,
   "An iterative exact algorithm for the weighted fair sequences problem",
   arXiv:2108.03024 (v1), https://arxiv.org/abs/2108.03024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2108_03024.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted Fair Sequences: Fixed-Length MIP Exactness and Tightness

This module formalizes the exactness of the fixed-length mixed-integer programming (MIP)
formulation and its integration into the iterative solution algorithm (`Algorithm 1`) from
Markus Sinnl, *"An iterative exact algorithm for the weighted fair sequences problem"*,
`arXiv:2108.03024v1` (`wfs-techreport.tex`).

## Main declarations

- **Canonical MIP feasibility**:
  `Papers.arxiv_2108_03024.isFixedLenMIPFeasible_canonical`.
- **Decoding MIP assignments to sequences**:
  `Papers.arxiv_2108_03024.seqOfMIP`,
  `Papers.arxiv_2108_03024.seqOfMIP_spec`,
  `Papers.arxiv_2108_03024.x_eq_canonicalX_seqOfMIP`,
  `Papers.arxiv_2108_03024.isFixedLenFeasible_seqOfMIP`.
- **Converse objective bound and nonnegativity**:
  `Papers.arxiv_2108_03024.nonneg_of_isFixedLenMIPFeasible`,
  `Papers.arxiv_2108_03024.wfsObj_seqOfMIP_le_theta`.
- **Canonical re-selection and active-constraint tightness**:
  `Papers.arxiv_2108_03024.exists_reselected_mip`,
  `Papers.arxiv_2108_03024.eq_circPred_of_objpred_eq`,
  `Papers.arxiv_2108_03024.eq_circSucc_of_objsucc_eq`.
- **Fixed-length MIP optimality equivalence and Algorithm 1 exactness**:
  `Papers.arxiv_2108_03024.fixedLenMIPOptVal`,
  `Papers.arxiv_2108_03024.fixedLenMIPOptVal_eq_fixedLenOptVal`,
  `Papers.arxiv_2108_03024.iterAlgMIPVal`,
  `Papers.arxiv_2108_03024.iterAlgMIPVal_eq_wfsOptVal`.

## Source correspondence

Anchored to `wfs-techreport.tex`:

- Fixed-length MIP formulation (``, equations `\eqref{eq:chosenmin}`–
  `\eqref{eq:objsucc}`, lines 179–205):
  `isFixedLenMIPFeasible_canonical`, `seqOfMIP`, `isFixedLenFeasible_seqOfMIP`,
  `wfsObj_seqOfMIP_le_theta`.
- Predecessor/successor relaxation, canonical re-selection, and tightness on active objective
  constraints (``, paragraph at line 207):
  `exists_reselected_mip`, `eq_circPred_of_objpred_eq`, `eq_circSucc_of_objsucc_eq`.
- Exactness of the fixed-length MIP and iterative algorithm (`Algorithm 1`, ``,
  lines 158–176):
  `fixedLenMIPOptVal`, `fixedLenMIPOptVal_eq_fixedLenOptVal`,
  `iterAlgMIPVal`, `iterAlgMIPVal_eq_wfsOptVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03024

/-! ### 1. Binary Partition of Unity and Circular Distance Helpers -/

section BinaryHelpers

/-- A family of binary `{0, 1}` integers summing to `1` has a unique index equal to `1`. -/
theorem existsUnique_eq_one_of_isBinaryInt_sum_eq_one {ι : Type*} [Fintype ι] {v : ι → ℤ}
    (hbin : ∀ i, IsBinaryInt (v i)) (hsum : ∑ i, v i = 1) :
    ∃! i : ι, v i = 1 := by
  classical
  have hex : ∃ i, v i = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∑ i, v i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hbin i).eq_zero_of_ne_one (hno i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  have hle : ∑ j ∈ ({i₀, i} : Finset ι), v j ≤ ∑ j : ι, v j :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hbin j).nonneg
  rw [Finset.sum_pair (Ne.symm hne), hi₀, hi, hsum] at hle
  omega

/-- A family of binary `{0, 1}` integers summing to `0` vanishes identically. -/
theorem eq_zero_of_isBinaryInt_sum_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℤ}
    (hbin : ∀ i, IsBinaryInt (v i)) (hsum : ∑ i, v i = 0) (i : ι) :
    v i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hbin j).nonneg).mp hsum i (Finset.mem_univ i)

/-- To any fixed position `t`, the forward circular distance `q ↦ circDist q t` is injective. -/
theorem circDist_injective_left {T' : ℕ} (t : Fin T') :
    Function.Injective (fun q : Fin T' ↦ circDist q t) := by
  intro q₁ q₂ hq
  ext
  simp only [circDist_def] at hq
  split_ifs at hq <;> omega

/-- Any sequence of length `0` has WFS objective value `0`. -/
theorem wfsObj_eq_zero_of_len_zero {α : Type*} [Fintype α] (w : α → ℕ) (S : Fin 0 → α) :
    wfsObj w S = 0 := by
  rw [wfsObj_def]
  refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) (Nat.zero_le _)
  have hzero : occCount S a = 0 := by
    rw [occCount_eq_zero_iff]
    intro t
    exact Fin.elim0 t
  rw [maxSymbolDist_eq_zero_iff.mpr hzero, Nat.mul_zero]

/-- For any positive sequence length `T'`, every feasible MIP objective value `θ` is nonnegative. -/
theorem nonneg_of_isFixedLenMIPFeasible {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    (hT : 0 < T') {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    0 ≤ θ := by
  let t₀ : Fin T' := ⟨0, hT⟩
  have hnonneg :
      0 ≤ ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t₀ t' : ℤ) * p i t₀ t' := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t' _ ↦ ?_
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (h.binary_p i t₀ t').nonneg
  exact le_trans hnonneg (h.sum_objpred_le t₀)

end BinaryHelpers

/-! ### 2. Canonical MIP Assignment Feasibility -/

section CanonicalMIPFeasible

/-- Evaluation of the predecessor objective sum on `canonicalP S` at position `t`. -/
theorem sum_canonicalP_obj_eq {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (S : Fin T' → α)
    (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * canonicalP S i t t' =
      (w (S t) : ℤ) * (circDist t (circPred S t) : ℤ) := by
  rw [Finset.sum_eq_single (S t)]
  · rw [Finset.sum_eq_single (circPred S t)]
    · rw [canonicalP_of_eq ⟨rfl, rfl⟩, mul_one]
    · intro t' _ ht'
      rw [canonicalP_of_not fun h ↦ ht' h.2.symm, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [canonicalP_of_not fun h ↦ hi h.1.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Evaluation of the successor objective sum on `canonicalS S` at position `t`. -/
theorem sum_canonicalS_obj_eq {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ} (S : Fin T' → α)
    (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * canonicalS S i t t' =
      (w (S t) : ℤ) * (circDist (circSucc S t) t : ℤ) := by
  rw [Finset.sum_eq_single (S t)]
  · rw [Finset.sum_eq_single (circSucc S t)]
    · rw [canonicalS_of_eq ⟨rfl, rfl⟩, mul_one]
    · intro t' _ ht'
      rw [canonicalS_of_not fun h ↦ ht' h.2.symm, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [canonicalS_of_not fun h ↦ hi h.1.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Pointwise predecessor weight-distance product at position `t` is bounded by `wfsObj w S`. -/
theorem mul_circDist_circPred_le_wfsObj {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ}
    (S : Fin T' → α) (t : Fin T') :
    w (S t) * circDist t (circPred S t) ≤ wfsObj w S := by
  have hdist : circDist t (circPred S t) ≤ maxSymbolDist S (S t) := by
    rw [maxSymbolDist_eq_sup_circPred]
    exact Finset.le_sup (f := fun u ↦ circDist u (circPred S u)) (mem_occFinset_iff.mpr rfl)
  exact le_trans (Nat.mul_le_mul_left (w (S t)) hdist) (mul_maxSymbolDist_le_wfsObj w S (S t))

/-- Pointwise successor weight-distance product at position `t` is bounded by `wfsObj w S`. -/
theorem mul_circDist_circSucc_le_wfsObj {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ}
    (S : Fin T' → α) (t : Fin T') :
    w (S t) * circDist (circSucc S t) t ≤ wfsObj w S := by
  have hdist : circDist (circSucc S t) t ≤ maxSymbolDist S (S t) := by
    rw [maxSymbolDist_eq_sup_circSucc]
    exact Finset.le_sup (f := fun u ↦ circDist (circSucc S u) u) (mem_occFinset_iff.mpr rfl)
  exact le_trans (Nat.mul_le_mul_left (w (S t)) hdist) (mul_maxSymbolDist_le_wfsObj w S (S t))

/-- Every fixed-length feasible sequence `S` induces a feasible MIP assignment
`(canonicalX S, canonicalP S, canonicalS S, wfsObj w S)`. -/
theorem isFixedLenMIPFeasible_canonical {α : Type*} [Fintype α] (w : α → ℕ) {f : α → ℕ}
    {T' : ℕ} {S : Fin T' → α} (hS : IsFixedLenFeasible f S) :
    IsFixedLenMIPFeasible w f T' (canonicalX S) (canonicalP S) (canonicalS S) (wfsObj w S : ℤ) := by
  refine IsFixedLenMIPFeasible.mk' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [sum_canonicalX_time]
    exact Int.ofNat_le.mpr (hS i)
  · intro t
    exact sum_canonicalX_sym S t
  · intro i t
    rw [sum_canonicalP_right, sub_self]
  · intro i t
    rw [sum_canonicalS_right, sub_self]
  · intro i t t'
    rw [canonicalS_eq_canonicalP, sub_self]
  · intro t
    rw [sum_canonicalP_obj_eq]
    have hle : (w (S t) : ℤ) * (circDist t (circPred S t) : ℤ) ≤ (wfsObj w S : ℤ) := by
      exact_mod_cast mul_circDist_circPred_le_wfsObj w S t
    omega
  · intro t
    rw [sum_canonicalS_obj_eq]
    have hle : (w (S t) : ℤ) * (circDist (circSucc S t) t : ℤ) ≤ (wfsObj w S : ℤ) := by
      exact_mod_cast mul_circDist_circSucc_le_wfsObj w S t
    omega
  · intro i t
    exact isBinaryInt_canonicalX S i t
  · intro i t t'
    exact isBinaryInt_canonicalP S i t t'
  · intro i t t'
    exact isBinaryInt_canonicalS S i t t'

end CanonicalMIPFeasible

/-! ### 3. Decoding MIP Position Variables to a Sequence -/

section DecodeMIPSequence

/-- Sequence `Fin T' → α` decoded from the binary position variables `x` of a feasible fixed-length
MIP assignment by selecting the unique symbol `i` with `x i t = 1` at each position `t`. -/
@[expose] noncomputable def seqOfMIP {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') : α :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one (fun i ↦ h.binary_x i t) (h.position t)).choose

lemma seqOfMIP_def {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    seqOfMIP h t =
      (existsUnique_eq_one_of_isBinaryInt_sum_eq_one (fun i ↦ h.binary_x i t)
        (h.position t)).choose := rfl

/-- At every position `t`, the decoded symbol `seqOfMIP h t` has `x (seqOfMIP h t) t = 1`. -/
theorem x_seqOfMIP_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    x (seqOfMIP h t) t = 1 :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one (fun i ↦ h.binary_x i t)
    (h.position t)).choose_spec.1

/-- Characterization of `x i t = 1` in terms of the decoded sequence `seqOfMIP h`. -/
theorem x_eq_one_iff_seqOfMIP_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α) (t : Fin T') :
    x i t = 1 ↔ seqOfMIP h t = i := by
  constructor
  · intro hi
    exact ((existsUnique_eq_one_of_isBinaryInt_sum_eq_one (fun j ↦ h.binary_x j t)
      (h.position t)).choose_spec.2 i hi).symm
  · rintro rfl
    exact x_seqOfMIP_eq_one h t

/-- Characterization of `x i t = 0` in terms of the decoded sequence `seqOfMIP h`. -/
theorem x_eq_zero_iff_seqOfMIP_ne {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α) (t : Fin T') :
    x i t = 0 ↔ seqOfMIP h t ≠ i := by
  constructor
  · intro hi heq
    have h1 : x i t = 1 := (x_eq_one_iff_seqOfMIP_eq h i t).mpr heq
    omega
  · intro hne
    exact (h.binary_x i t).eq_zero_of_ne_one fun h1 ↦ hne ((x_eq_one_iff_seqOfMIP_eq h i t).mp h1)

/-- Existence and uniqueness specification for `seqOfMIP h t`. -/
theorem seqOfMIP_spec {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    x (seqOfMIP h t) t = 1 ∧ ∀ i, x i t = 1 → i = seqOfMIP h t :=
  ⟨x_seqOfMIP_eq_one h t, fun i hi ↦ ((x_eq_one_iff_seqOfMIP_eq h i t).mp hi).symm⟩

/-- Every feasible MIP `x`-assignment coincides identically with `canonicalX (seqOfMIP h)`. -/
theorem x_eq_canonicalX_seqOfMIP {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (i : α) (t : Fin T') :
    x i t = canonicalX (seqOfMIP h) i t := by
  by_cases hst : seqOfMIP h t = i
  · rw [(x_eq_one_iff_seqOfMIP_eq h i t).mpr hst, canonicalX_of_eq hst]
  · rw [(x_eq_zero_iff_seqOfMIP_ne h i t).mpr hst, canonicalX_of_ne hst]

/-- The decoded sequence `seqOfMIP h` satisfies the fixed-length frequency constraints `f`. -/
theorem isFixedLenFeasible_seqOfMIP {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    IsFixedLenFeasible f (seqOfMIP h) := by
  intro i
  have hle : (f i : ℤ) ≤ (occCount (seqOfMIP h) i : ℤ) := by
    calc
      (f i : ℤ) ≤ ∑ t : Fin T', x i t := h.chosenmin i
      _ = ∑ t : Fin T', canonicalX (seqOfMIP h) i t :=
        Finset.sum_congr rfl fun t _ ↦ x_eq_canonicalX_seqOfMIP h i t
      _ = (occCount (seqOfMIP h) i : ℤ) := sum_canonicalX_time (seqOfMIP h) i
  exact Int.ofNat_le.mp hle

/-- Decoding the canonical MIP assignment of `S` recovers `S`. -/
theorem seqOfMIP_isFixedLenMIPFeasible_canonical {α : Type*} [Fintype α] (w : α → ℕ)
    {f : α → ℕ} {T' : ℕ} {S : Fin T' → α} (hS : IsFixedLenFeasible f S) :
    seqOfMIP (isFixedLenMIPFeasible_canonical w hS) = S := by
  ext t
  rw [← x_eq_one_iff_seqOfMIP_eq]
  exact canonicalX_of_eq rfl

end DecodeMIPSequence

/-! ### 4. Selected Predecessor/Successor Indices and Converse Objective Bound -/

section ConverseObjectiveBound

/-- The unique predecessor position `t'` selected by `p (seqOfMIP h t) t t' = 1`. -/
@[expose] noncomputable def mipPred {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') : Fin T' :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
    (fun t' ↦ h.binary_p (seqOfMIP h t) t t')
    ((h.sum_p (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose

lemma mipPred_def {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    mipPred h t =
      (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
        (fun t' ↦ h.binary_p (seqOfMIP h t) t t')
        ((h.sum_p (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose := rfl

/-- At position `t`, `p (seqOfMIP h t) t (mipPred h t) = 1`. -/
theorem p_mipPred_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    p (seqOfMIP h t) t (mipPred h t) = 1 :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
    (fun t' ↦ h.binary_p (seqOfMIP h t) t t')
    ((h.sum_p (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose_spec.1

/-- Characterization of `p (seqOfMIP h t) t t' = 1` via `mipPred h t = t'`. -/
theorem p_eq_one_iff_mipPred_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t t' : Fin T') :
    p (seqOfMIP h t) t t' = 1 ↔ mipPred h t = t' := by
  constructor
  · intro hp
    exact ((existsUnique_eq_one_of_isBinaryInt_sum_eq_one
      (fun u ↦ h.binary_p (seqOfMIP h t) t u)
      ((h.sum_p (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose_spec.2 t' hp).symm
  · rintro rfl
    exact p_mipPred_eq_one h t

/-- For any symbol `i ≠ seqOfMIP h t`, all `p i t t'` vanish. -/
theorem p_eq_zero_of_ne_seqOfMIP {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {i : α} {t : Fin T'}
    (hi : i ≠ seqOfMIP h t) (t' : Fin T') :
    p i t t' = 0 := by
  have hsum : ∑ u : Fin T', p i t u = 0 :=
    (h.sum_p i t).trans ((x_eq_zero_iff_seqOfMIP_ne h i t).mpr hi.symm)
  exact eq_zero_of_isBinaryInt_sum_eq_zero (fun u ↦ h.binary_p i t u) hsum t'

/-- Linking constraint `\eqref{eq:predsuc}` yields `s (seqOfMIP h t) (mipPred h t) t = 1`. -/
theorem s_seqOfMIP_mipPred_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    s (seqOfMIP h t) (mipPred h t) t = 1 :=
  (h.s_eq_p (seqOfMIP h t) (mipPred h t) t).trans (p_mipPred_eq_one h t)

/-- Successor aggregation `\eqref{eq:succ}` forces `x (seqOfMIP h t) (mipPred h t) = 1`. -/
theorem x_seqOfMIP_mipPred_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    x (seqOfMIP h t) (mipPred h t) = 1 := by
  have hle : (1 : ℤ) ≤ x (seqOfMIP h t) (mipPred h t) := by
    calc
      (1 : ℤ) = s (seqOfMIP h t) (mipPred h t) t := (s_seqOfMIP_mipPred_eq_one h t).symm
      _ ≤ ∑ u : Fin T', s (seqOfMIP h t) (mipPred h t) u :=
        Finset.single_le_sum (fun u _ ↦ (h.binary_s _ _ u).nonneg) (Finset.mem_univ t)
      _ = x (seqOfMIP h t) (mipPred h t) := h.sum_s (seqOfMIP h t) (mipPred h t)
  exact le_antisymm (h.binary_x _ _).le_one hle

/-- The selected predecessor position `mipPred h t` carries the same symbol as `t` in
`seqOfMIP h`. -/
@[simp]
theorem seqOfMIP_mipPred {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    seqOfMIP h (mipPred h t) = seqOfMIP h t :=
  (x_eq_one_iff_seqOfMIP_eq h (seqOfMIP h t) (mipPred h t)).mp (x_seqOfMIP_mipPred_eq_one h t)

/-- The true circular predecessor distance at `t` never exceeds the MIP-selected distance
`circDist t (mipPred h t)`. -/
theorem circDist_circPred_le_mipPred {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    circDist t (circPred (seqOfMIP h) t) ≤ circDist t (mipPred h t) :=
  circDist_circPred_le_of_eq (seqOfMIP_mipPred h t)

/-- Evaluation of the predecessor objective sum in `\eqref{eq:objpred}` at position `t`. -/
theorem sum_p_obj_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t t' : ℤ) * p i t t' =
      (w (seqOfMIP h t) : ℤ) * (circDist t (mipPred h t) : ℤ) := by
  rw [Finset.sum_eq_single (seqOfMIP h t)]
  · rw [Finset.sum_eq_single (mipPred h t)]
    · rw [p_mipPred_eq_one h t, mul_one]
    · intro t' _ ht'
      have hp0 : p (seqOfMIP h t) t t' = 0 :=
        (h.binary_p _ _ _).eq_zero_of_ne_one fun h1 ↦
          ht' ((p_eq_one_iff_mipPred_eq h t t').mp h1).symm
      rw [hp0, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [p_eq_zero_of_ne_seqOfMIP h hi t', mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- At every position `t`, the true predecessor weight-distance product of `seqOfMIP h` is at most
the MIP objective `θ`. -/
theorem mul_circDist_circPred_le_theta {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    (w (seqOfMIP h t) : ℤ) * (circDist t (circPred (seqOfMIP h) t) : ℤ) ≤ θ := by
  have hdist : (circDist t (circPred (seqOfMIP h) t) : ℤ) ≤ (circDist t (mipPred h t) : ℤ) :=
    Int.ofNat_le.mpr (circDist_circPred_le_mipPred h t)
  have hmul : (w (seqOfMIP h t) : ℤ) * (circDist t (circPred (seqOfMIP h) t) : ℤ) ≤
      (w (seqOfMIP h t) : ℤ) * (circDist t (mipPred h t) : ℤ) :=
    Int.mul_le_mul_of_nonneg_left hdist (Int.natCast_nonneg _)
  exact le_trans hmul (by rw [← sum_p_obj_eq h t]; exact h.sum_objpred_le t)

/-- Converse objective bound for nonnegative `θ`: `wfsObj w (seqOfMIP h) ≤ θ`. -/
theorem wfsObj_seqOfMIP_le_theta_of_nonneg {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (hθ : 0 ≤ θ) :
    (wfsObj w (seqOfMIP h) : ℤ) ≤ θ := by
  have hall : ∀ a : α, (w a : ℤ) * (maxSymbolDist (seqOfMIP h) a : ℤ) ≤ θ := by
    intro a
    by_cases hocc : occCount (seqOfMIP h) a = 0
    · rw [maxSymbolDist_eq_zero_iff.mpr hocc, Nat.cast_zero, mul_zero]
      exact hθ
    · have hne : (occFinset (seqOfMIP h) a).Nonempty := by
        rw [← Finset.card_pos, ← occCount_def]
        exact Nat.pos_of_ne_zero hocc
      obtain ⟨t, ht_mem, hsup⟩ :=
        Finset.exists_mem_eq_sup (occFinset (seqOfMIP h) a) hne
          (fun u ↦ circDist u (circPred (seqOfMIP h) u))
      have hSt : seqOfMIP h t = a := mem_occFinset_iff.mp ht_mem
      have hmax : maxSymbolDist (seqOfMIP h) a = circDist t (circPred (seqOfMIP h) t) := by
        rw [maxSymbolDist_eq_sup_circPred, hsup]
      rw [hmax, ← hSt]
      exact mul_circDist_circPred_le_theta h t
  have hle_nat : wfsObj w (seqOfMIP h) ≤ θ.toNat := by
    rw [wfsObj_le_iff]
    intro a
    have ha : ((w a * maxSymbolDist (seqOfMIP h) a : ℕ) : ℤ) ≤ θ := by
      push_cast
      exact hall a
    exact (Int.le_toNat hθ).mpr ha
  exact (Int.ofNat_le.mpr hle_nat).trans ((Int.le_toNat hθ).mp (le_refl θ.toNat))

/-- Converse objective bound for positive sequence length `T'`: `wfsObj w (seqOfMIP h) ≤ θ`. -/
theorem wfsObj_seqOfMIP_le_theta {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    (hT : 0 < T') {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    (wfsObj w (seqOfMIP h) : ℤ) ≤ θ :=
  wfsObj_seqOfMIP_le_theta_of_nonneg h (nonneg_of_isFixedLenMIPFeasible hT h)

end ConverseObjectiveBound

/-! ### 5. Canonical Re-selection and Tightness at Active Objective Constraints -/

section ReselectionAndTightness

/-- Replacing `(p, s, θ)` in any feasible MIP solution `(x, p, s, θ)` with the canonical
predecessor/successor indicators `canonicalP (seqOfMIP h)`, `canonicalS (seqOfMIP h)` and
`wfsObj w (seqOfMIP h)` preserves `x` and yields a feasible MIP assignment. -/
theorem isFixedLenMIPFeasible_canonicalP_canonicalS {α : Type*} [Fintype α] {w f : α → ℕ}
    {T' : ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    IsFixedLenMIPFeasible w f T' x (canonicalP (seqOfMIP h)) (canonicalS (seqOfMIP h))
      (wfsObj w (seqOfMIP h) : ℤ) := by
  have hcan := isFixedLenMIPFeasible_canonical w (isFixedLenFeasible_seqOfMIP h)
  have hx : canonicalX (seqOfMIP h) = x := by
    ext i t
    exact (x_eq_canonicalX_seqOfMIP h i t).symm
  rwa [hx] at hcan

/-- Canonical re-selection: for any feasible MIP assignment `(x, p, s, θ)` with `0 < T'`, keeping
`x` fixed and re-selecting `(p', s', θ') = (canonicalP S, canonicalS S, wfsObj w S)` with
`S = seqOfMIP h` gives a feasible MIP assignment with `θ' ≤ θ`. -/
theorem exists_reselected_mip {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    (hT : 0 < T') {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    ∃ p' s' θ',
      p' = canonicalP (seqOfMIP h) ∧
      s' = canonicalS (seqOfMIP h) ∧
      θ' = (wfsObj w (seqOfMIP h) : ℤ) ∧
      IsFixedLenMIPFeasible w f T' x p' s' θ' ∧
      θ' ≤ θ :=
  ⟨canonicalP (seqOfMIP h), canonicalS (seqOfMIP h), (wfsObj w (seqOfMIP h) : ℤ),
    rfl, rfl, rfl, isFixedLenMIPFeasible_canonicalP_canonicalS h, wfsObj_seqOfMIP_le_theta hT h⟩

/-- Whenever `0 < wfsObj w S`, there exists a bottleneck position `t` with `0 < w (S t)` whose
circular predecessor weight-distance product attains `wfsObj w S`. -/
theorem exists_bottleneck_circPred {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ}
    (S : Fin T' → α) (hpos : 0 < wfsObj w S) :
    ∃ t : Fin T', 0 < w (S t) ∧ wfsObj w S = w (S t) * circDist t (circPred S t) := by
  have huniv : (Finset.univ : Finset α).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [wfsObj_def, hempty, Finset.sup_empty] at hpos
    simp at hpos
  obtain ⟨a, _, ha_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset α) huniv (fun b ↦ w b * maxSymbolDist S b)
  rw [← wfsObj_def] at ha_sup
  have hwa : 0 < w a := by
    by_contra hw0
    rw [Nat.eq_zero_of_not_pos hw0, Nat.zero_mul] at ha_sup
    omega
  have hmax_pos : 0 < maxSymbolDist S a := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, Nat.mul_zero] at ha_sup
    omega
  have hocc_ne : (occFinset S a).Nonempty := by
    rw [← Finset.card_pos, ← occCount_def]
    by_contra hocc0
    rw [maxSymbolDist_eq_zero_iff.mpr (Nat.eq_zero_of_not_pos hocc0)] at hmax_pos
    omega
  obtain ⟨t, ht_mem, ht_sup⟩ :=
    Finset.exists_mem_eq_sup (occFinset S a) hocc_ne (fun u ↦ circDist u (circPred S u))
  have hSt : S t = a := mem_occFinset_iff.mp ht_mem
  refine ⟨t, hSt ▸ hwa, ?_⟩
  rw [ha_sup, hSt, maxSymbolDist_eq_sup_circPred, ht_sup]

/-- Whenever `0 < wfsObj w S`, there exists a bottleneck position `t` with `0 < w (S t)` whose
circular successor weight-distance product attains `wfsObj w S`. -/
theorem exists_bottleneck_circSucc {α : Type*} [Fintype α] (w : α → ℕ) {T' : ℕ}
    (S : Fin T' → α) (hpos : 0 < wfsObj w S) :
    ∃ t : Fin T', 0 < w (S t) ∧ wfsObj w S = w (S t) * circDist (circSucc S t) t := by
  have huniv : (Finset.univ : Finset α).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [wfsObj_def, hempty, Finset.sup_empty] at hpos
    simp at hpos
  obtain ⟨a, _, ha_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.univ : Finset α) huniv (fun b ↦ w b * maxSymbolDist S b)
  rw [← wfsObj_def] at ha_sup
  have hwa : 0 < w a := by
    by_contra hw0
    rw [Nat.eq_zero_of_not_pos hw0, Nat.zero_mul] at ha_sup
    omega
  have hmax_pos : 0 < maxSymbolDist S a := by
    by_contra hm0
    rw [Nat.eq_zero_of_not_pos hm0, Nat.mul_zero] at ha_sup
    omega
  have hocc_ne : (occFinset S a).Nonempty := by
    rw [← Finset.card_pos, ← occCount_def]
    by_contra hocc0
    rw [maxSymbolDist_eq_zero_iff.mpr (Nat.eq_zero_of_not_pos hocc0)] at hmax_pos
    omega
  obtain ⟨t, ht_mem, ht_sup⟩ :=
    Finset.exists_mem_eq_sup (occFinset S a) hocc_ne (fun u ↦ circDist (circSucc S u) u)
  have hSt : S t = a := mem_occFinset_iff.mp ht_mem
  refine ⟨t, hSt ▸ hwa, ?_⟩
  rw [ha_sup, hSt, maxSymbolDist_eq_sup_circSucc, ht_sup]

/-- Tightness of predecessor selection: when `θ = wfsObj w (seqOfMIP h)`, a bottleneck predecessor
objective constraint at position `t` holds with equality, and `0 < w (seqOfMIP h t)`, any
selected `t'` with `p (seqOfMIP h t) t t' = 1` achieves the exact circular predecessor distance
`circDist t (circPred (seqOfMIP h) t)`. -/
theorem circDist_eq_circDist_circPred_of_objpred_eq {α : Type*} [Fintype α] {w f : α → ℕ}
    {T' : ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {t t' : Fin T'}
    (hθ : θ = (wfsObj w (seqOfMIP h) : ℤ))
    (hbottle : wfsObj w (seqOfMIP h) ≤ w (seqOfMIP h t) * circDist t (circPred (seqOfMIP h) t))
    (heq : θ = ∑ i : α, ∑ u : Fin T', (w i : ℤ) * (circDist t u : ℤ) * p i t u)
    (hw : 0 < w (seqOfMIP h t)) (hp : p (seqOfMIP h t) t t' = 1) :
    circDist t t' = circDist t (circPred (seqOfMIP h) t) := by
  have ht' : mipPred h t = t' := (p_eq_one_iff_mipPred_eq h t t').mp hp
  have hle_opt : circDist t (circPred (seqOfMIP h) t) ≤ circDist t t' :=
    ht' ▸ circDist_circPred_le_mipPred h t
  have hobj_eq : (w (seqOfMIP h t) : ℤ) * (circDist t (mipPred h t) : ℤ) =
      (wfsObj w (seqOfMIP h) : ℤ) :=
    (sum_p_obj_eq h t).symm.trans (heq.symm.trans hθ)
  have hbottle_int : (wfsObj w (seqOfMIP h) : ℤ) ≤
      (w (seqOfMIP h t) : ℤ) * (circDist t (circPred (seqOfMIP h) t) : ℤ) := by
    exact_mod_cast hbottle
  have hmul_int : (w (seqOfMIP h t) : ℤ) * (circDist t t' : ℤ) ≤
      (w (seqOfMIP h t) : ℤ) * (circDist t (circPred (seqOfMIP h) t) : ℤ) := by
    rw [← ht']
    exact hobj_eq.le.trans hbottle_int
  have hmul_le : w (seqOfMIP h t) * circDist t t' ≤
      w (seqOfMIP h t) * circDist t (circPred (seqOfMIP h) t) := by
    exact_mod_cast hmul_int
  exact le_antisymm (Nat.le_of_mul_le_mul_left hmul_le hw) hle_opt

/-- When `θ = wfsObj w (seqOfMIP h)`, a bottleneck predecessor objective constraint holds with
equality at `t`, and `0 < w (seqOfMIP h t)`, the selected `t'` with `p (seqOfMIP h t) t t' = 1`
is uniquely the true circular predecessor `circPred (seqOfMIP h) t`. -/
theorem eq_circPred_of_objpred_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {t t' : Fin T'}
    (hθ : θ = (wfsObj w (seqOfMIP h) : ℤ))
    (hbottle : wfsObj w (seqOfMIP h) ≤ w (seqOfMIP h t) * circDist t (circPred (seqOfMIP h) t))
    (heq : θ = ∑ i : α, ∑ u : Fin T', (w i : ℤ) * (circDist t u : ℤ) * p i t u)
    (hw : 0 < w (seqOfMIP h t)) (hp : p (seqOfMIP h t) t t' = 1) :
    t' = circPred (seqOfMIP h) t :=
  circDist_injective_right t (circDist_eq_circDist_circPred_of_objpred_eq h hθ hbottle heq hw hp)

/-- The unique successor position `t'` selected by `s (seqOfMIP h t) t t' = 1`. -/
@[expose] noncomputable def mipSucc {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') : Fin T' :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
    (fun t' ↦ h.binary_s (seqOfMIP h t) t t')
    ((h.sum_s (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose

lemma mipSucc_def {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    mipSucc h t =
      (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
        (fun t' ↦ h.binary_s (seqOfMIP h t) t t')
        ((h.sum_s (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose := rfl

/-- At position `t`, `s (seqOfMIP h t) t (mipSucc h t) = 1`. -/
theorem s_mipSucc_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    s (seqOfMIP h t) t (mipSucc h t) = 1 :=
  (existsUnique_eq_one_of_isBinaryInt_sum_eq_one
    (fun t' ↦ h.binary_s (seqOfMIP h t) t t')
    ((h.sum_s (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose_spec.1

/-- Characterization of `s (seqOfMIP h t) t t' = 1` via `mipSucc h t = t'`. -/
theorem s_eq_one_iff_mipSucc_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t t' : Fin T') :
    s (seqOfMIP h t) t t' = 1 ↔ mipSucc h t = t' := by
  constructor
  · intro hs
    exact ((existsUnique_eq_one_of_isBinaryInt_sum_eq_one
      (fun u ↦ h.binary_s (seqOfMIP h t) t u)
      ((h.sum_s (seqOfMIP h t) t).trans (x_seqOfMIP_eq_one h t))).choose_spec.2 t' hs).symm
  · rintro rfl
    exact s_mipSucc_eq_one h t

/-- For any symbol `i ≠ seqOfMIP h t`, all `s i t t'` vanish. -/
theorem s_eq_zero_of_ne_seqOfMIP {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {i : α} {t : Fin T'}
    (hi : i ≠ seqOfMIP h t) (t' : Fin T') :
    s i t t' = 0 := by
  have hsum : ∑ u : Fin T', s i t u = 0 :=
    (h.sum_s i t).trans ((x_eq_zero_iff_seqOfMIP_ne h i t).mpr hi.symm)
  exact eq_zero_of_isBinaryInt_sum_eq_zero (fun u ↦ h.binary_s i t u) hsum t'

/-- Linking constraint `\eqref{eq:predsuc}` yields `p (seqOfMIP h t) (mipSucc h t) t = 1`. -/
theorem p_seqOfMIP_mipSucc_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    p (seqOfMIP h t) (mipSucc h t) t = 1 :=
  (h.s_eq_p (seqOfMIP h t) t (mipSucc h t)).symm.trans (s_mipSucc_eq_one h t)

/-- Predecessor aggregation `\eqref{eq:pred}` forces `x (seqOfMIP h t) (mipSucc h t) = 1`. -/
theorem x_seqOfMIP_mipSucc_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    x (seqOfMIP h t) (mipSucc h t) = 1 := by
  have hle : (1 : ℤ) ≤ x (seqOfMIP h t) (mipSucc h t) := by
    calc
      (1 : ℤ) = p (seqOfMIP h t) (mipSucc h t) t := (p_seqOfMIP_mipSucc_eq_one h t).symm
      _ ≤ ∑ u : Fin T', p (seqOfMIP h t) (mipSucc h t) u :=
        Finset.single_le_sum (fun u _ ↦ (h.binary_p _ _ u).nonneg) (Finset.mem_univ t)
      _ = x (seqOfMIP h t) (mipSucc h t) := h.sum_p (seqOfMIP h t) (mipSucc h t)
  exact le_antisymm (h.binary_x _ _).le_one hle

/-- The selected successor position `mipSucc h t` carries the same symbol as `t` in
`seqOfMIP h`. -/
@[simp]
theorem seqOfMIP_mipSucc {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    seqOfMIP h (mipSucc h t) = seqOfMIP h t :=
  (x_eq_one_iff_seqOfMIP_eq h (seqOfMIP h t) (mipSucc h t)).mp (x_seqOfMIP_mipSucc_eq_one h t)

/-- The true circular successor distance at `t` never exceeds the MIP-selected distance
`circDist (mipSucc h t) t`. -/
theorem circDist_circSucc_le_mipSucc {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    circDist (circSucc (seqOfMIP h) t) t ≤ circDist (mipSucc h t) t :=
  circDist_circSucc_le_of_eq (seqOfMIP_mipSucc h t)

/-- Evaluation of the successor objective sum in `\eqref{eq:objsucc}` at position `t`. -/
theorem sum_s_obj_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) (t : Fin T') :
    ∑ i : α, ∑ t' : Fin T', (w i : ℤ) * (circDist t' t : ℤ) * s i t t' =
      (w (seqOfMIP h t) : ℤ) * (circDist (mipSucc h t) t : ℤ) := by
  rw [Finset.sum_eq_single (seqOfMIP h t)]
  · rw [Finset.sum_eq_single (mipSucc h t)]
    · rw [s_mipSucc_eq_one h t, mul_one]
    · intro t' _ ht'
      have hs0 : s (seqOfMIP h t) t t' = 0 :=
        (h.binary_s _ _ _).eq_zero_of_ne_one fun h1 ↦
          ht' ((s_eq_one_iff_mipSucc_eq h t t').mp h1).symm
      rw [hs0, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · intro i _ hi
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    rw [s_eq_zero_of_ne_seqOfMIP h hi t', mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Tightness of successor selection: when `θ = wfsObj w (seqOfMIP h)`, a bottleneck successor
objective constraint at position `t` holds with equality, and `0 < w (seqOfMIP h t)`, any
selected `t'` with `s (seqOfMIP h t) t t' = 1` achieves the exact circular successor distance
`circDist (circSucc (seqOfMIP h) t) t`. -/
theorem circDist_eq_circDist_circSucc_of_objsucc_eq {α : Type*} [Fintype α] {w f : α → ℕ}
    {T' : ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {t t' : Fin T'}
    (hθ : θ = (wfsObj w (seqOfMIP h) : ℤ))
    (hbottle : wfsObj w (seqOfMIP h) ≤ w (seqOfMIP h t) * circDist (circSucc (seqOfMIP h) t) t)
    (heq : θ = ∑ i : α, ∑ u : Fin T', (w i : ℤ) * (circDist u t : ℤ) * s i t u)
    (hw : 0 < w (seqOfMIP h t)) (hs : s (seqOfMIP h t) t t' = 1) :
    circDist t' t = circDist (circSucc (seqOfMIP h) t) t := by
  have ht' : mipSucc h t = t' := (s_eq_one_iff_mipSucc_eq h t t').mp hs
  have hle_opt : circDist (circSucc (seqOfMIP h) t) t ≤ circDist t' t :=
    ht' ▸ circDist_circSucc_le_mipSucc h t
  have hobj_eq : (w (seqOfMIP h t) : ℤ) * (circDist (mipSucc h t) t : ℤ) =
      (wfsObj w (seqOfMIP h) : ℤ) :=
    (sum_s_obj_eq h t).symm.trans (heq.symm.trans hθ)
  have hbottle_int : (wfsObj w (seqOfMIP h) : ℤ) ≤
      (w (seqOfMIP h t) : ℤ) * (circDist (circSucc (seqOfMIP h) t) t : ℤ) := by
    exact_mod_cast hbottle
  have hmul_int : (w (seqOfMIP h t) : ℤ) * (circDist t' t : ℤ) ≤
      (w (seqOfMIP h t) : ℤ) * (circDist (circSucc (seqOfMIP h) t) t : ℤ) := by
    rw [← ht']
    exact hobj_eq.le.trans hbottle_int
  have hmul_le : w (seqOfMIP h t) * circDist t' t ≤
      w (seqOfMIP h t) * circDist (circSucc (seqOfMIP h) t) t := by
    exact_mod_cast hmul_int
  exact le_antisymm (Nat.le_of_mul_le_mul_left hmul_le hw) hle_opt

/-- When `θ = wfsObj w (seqOfMIP h)`, a bottleneck successor objective constraint holds with
equality at `t`, and `0 < w (seqOfMIP h t)`, the selected `t'` with `s (seqOfMIP h t) t t' = 1`
is uniquely the true circular successor `circSucc (seqOfMIP h) t`. -/
theorem eq_circSucc_of_objsucc_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) {t t' : Fin T'}
    (hθ : θ = (wfsObj w (seqOfMIP h) : ℤ))
    (hbottle : wfsObj w (seqOfMIP h) ≤ w (seqOfMIP h t) * circDist (circSucc (seqOfMIP h) t) t)
    (heq : θ = ∑ i : α, ∑ u : Fin T', (w i : ℤ) * (circDist u t : ℤ) * s i t u)
    (hw : 0 < w (seqOfMIP h t)) (hs : s (seqOfMIP h t) t t' = 1) :
    t' = circSucc (seqOfMIP h) t :=
  circDist_injective_left t (circDist_eq_circDist_circSucc_of_objsucc_eq h hθ hbottle heq hw hs)

end ReselectionAndTightness

/-! ### 6. Fixed-Length MIP Optimality Equivalence and Algorithm 1 Exactness -/

section MIPOptimalityEquivalence

/-- Optimal objective value in `ℕ∞` of the fixed-length WFS MIP formulation of length `T'`
(`⊤` if the MIP is infeasible). -/
@[expose] noncomputable def fixedLenMIPOptVal {α : Type*} [Fintype α] (w f : α → ℕ)
    (T' : ℕ) : ℕ∞ :=
  sInf ((fun θ : ℤ ↦ (θ.toNat : ℕ∞)) '' {θ : ℤ | ∃ x p s, IsFixedLenMIPFeasible w f T' x p s θ})

lemma fixedLenMIPOptVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) :
    fixedLenMIPOptVal w f T' =
      sInf ((fun θ : ℤ ↦ (θ.toNat : ℕ∞)) ''
        {θ : ℤ | ∃ x p s, IsFixedLenMIPFeasible w f T' x p s θ}) := rfl

/-- Exactness of the fixed-length MIP formulation: its optimal value coincides with
`fixedLenOptVal w f T'` for every `T' : ℕ`. -/
theorem fixedLenMIPOptVal_eq_fixedLenOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) :
    fixedLenMIPOptVal w f T' = fixedLenOptVal w f T' := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨S, hS, rfl⟩
    refine sInf_le ⟨(wfsObj w S : ℤ),
      ⟨canonicalX S, canonicalP S, canonicalS S, isFixedLenMIPFeasible_canonical w hS⟩, ?_⟩
    simp
  · refine le_sInf ?_
    rintro _ ⟨θ, ⟨x, p, s, h⟩, rfl⟩
    refine le_trans (sInf_le ⟨seqOfMIP h, isFixedLenFeasible_seqOfMIP h, rfl⟩) ?_
    dsimp only
    rw [ENat.natCast_le_natCast]
    rcases Nat.eq_zero_or_pos T' with rfl | hT
    · rw [wfsObj_eq_zero_of_len_zero]
      exact Nat.zero_le _
    · have hθ : 0 ≤ θ := nonneg_of_isFixedLenMIPFeasible hT h
      have hle : (wfsObj w (seqOfMIP h) : ℤ) ≤ θ := wfsObj_seqOfMIP_le_theta hT h
      exact (Int.le_toNat hθ).mpr hle

/-- Whenever `α` is nonempty and `∑ a, f a ≤ T'`, there exists a feasible fixed-length MIP
assignment attaining `fixedLenMIPOptVal w f T'`. -/
theorem exists_eq_fixedLenMIPOptVal {α : Type*} [Fintype α] [Nonempty α] (w f : α → ℕ)
    {T' : ℕ} (h : ∑ a, f a ≤ T') :
    ∃ x p s θ, IsFixedLenMIPFeasible w f T' x p s θ ∧
      (θ.toNat : ℕ∞) = fixedLenMIPOptVal w f T' := by
  obtain ⟨S, hS, hSopt⟩ := exists_eq_fixedLenOptVal w f h
  refine ⟨canonicalX S, canonicalP S, canonicalS S, (wfsObj w S : ℤ),
    isFixedLenMIPFeasible_canonical w hS, ?_⟩
  simp [hSopt, fixedLenMIPOptVal_eq_fixedLenOptVal]

/-- Output value in `ℕ∞` of `Algorithm 1` when each fixed-length subproblem `T' ∈ [∑ a, f a, T]`
is solved via the fixed-length MIP model. -/
@[expose] noncomputable def iterAlgMIPVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) : ℕ∞ :=
  (Finset.Icc (∑ a, f a) T).inf (fixedLenMIPOptVal w f)

lemma iterAlgMIPVal_def {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    iterAlgMIPVal w f T = (Finset.Icc (∑ a, f a) T).inf (fixedLenMIPOptVal w f) := rfl

/-- End-to-end exactness of `Algorithm 1` backed by the fixed-length MIP formulation:
minimizing `fixedLenMIPOptVal w f T'` over `T' ∈ [∑ a, f a, T]` equals the global optimal WFS
objective value `wfsOptVal w f T`. -/
theorem iterAlgMIPVal_eq_wfsOptVal {α : Type*} [Fintype α] (w f : α → ℕ) (T : ℕ) :
    iterAlgMIPVal w f T = wfsOptVal w f T := by
  rw [iterAlgMIPVal_def]
  have hcongr : (Finset.Icc (∑ a, f a) T).inf (fixedLenMIPOptVal w f) =
      (Finset.Icc (∑ a, f a) T).inf (fixedLenOptVal w f) :=
    Finset.inf_congr rfl fun T' _ ↦ fixedLenMIPOptVal_eq_fixedLenOptVal w f T'
  rw [hcongr, ← iterAlgVal_def]
  exact iterAlgVal_eq_wfsOptVal w f T

end MIPOptimalityEquivalence

end Papers.arxiv_2108_03024
