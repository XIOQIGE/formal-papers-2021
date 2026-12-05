module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.Cube3DModels

/-!
# 3D Cube Even-Spin Disorder Example 1 and Table 2 (Section 4.4)

This module formalizes Section 4.4 Example 1 (``), Table 2
(``), and equation `` of `arXiv:2103.08425v1` under
standard Lean axioms:
1. Centrally symmetric eigenvector weights $W_i = i + 1$ ($i = 0, \dots, 7$),
   $W_{15-i} = W_i$ (`table2HalfWeights`, `table2Weights`).
2. The 64 free odd-parity couplings `table2KFree` (`IsEvenFreeCoupling table2KFree`), exact
   vanishing of all 64 odd-size derived couplings (`table2_odd_derivedCouplings_eq_zero`), and
   spin-reversal invariance of the full Hamiltonian (`table2_combinedCoupling_isEven`).
3. Rigorous kernel-checked numerical verification (`table2_all_derivedCouplings_close`) that all
   127 derived couplings match Table 2 (`table2KTable`) to within `≤ 1 / 10 ^ 12`.
4. Verified enclosures for the Perron eigenvalue $\lambda_{\max} \approx 38.0895468788$ and
   free energy $-f / (k_B T) = \ln \lambda_{\max} \approx 3.639939884353$
   (`table2_lambdaMax_and_freeEnergy`), together with fixed-cross-section and growing-lattice
   thermodynamic limits (`table2_tendsto_freeEnergy`, `table2_tendsto_freeEnergy_growingLattice`).

## Main declarations

- `Papers.arxiv_2103_08425.table2HalfWeights`, `Papers.arxiv_2103_08425.table2Weights`:
  Table 2 eigenvector weights $W_i = i + 1$ ($i = 0, \dots, 7$) and symmetric extension.
- `Papers.arxiv_2103_08425.table2RowIdx`, `Papers.arxiv_2103_08425.table2FinToSpin7`:
  subset-to-row-index and spin-tuple encodings on $7$ bits.
- `Papers.arxiv_2103_08425.table2KFree`, `Papers.arxiv_2103_08425.table2KTable`,
  `Papers.arxiv_2103_08425.table2KFree_isEven`: Table 2 free couplings and tabulated derived
  couplings.
- `Papers.arxiv_2103_08425.table2_odd_derivedCouplings_eq_zero`,
  `Papers.arxiv_2103_08425.table2_combinedCoupling_isEven`,
  `Papers.arxiv_2103_08425.table2_all_derivedCouplings_close`: odd-coupling vanishing and
  verified $< 10^{-11}$ agreement across all 127 Table 2 derived couplings.
- `Papers.arxiv_2103_08425.table2_lambdaMax_and_freeEnergy`,
  `Papers.arxiv_2103_08425.table2_eigenvector_eq`,
  `Papers.arxiv_2103_08425.table2_perronRoot_eq`,
  `Papers.arxiv_2103_08425.table2_tendsto_freeEnergy`,
  `Papers.arxiv_2103_08425.table2_tendsto_freeEnergy_growingLattice`: Perron eigenvalue,
  free-energy enclosure (``), and thermodynamic limits.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``, ``: `table2HalfWeights`, `table2Weights`,
  `table2KFree`, `table2KTable`, `table2KFree_isEven`, `table2_odd_derivedCouplings_eq_zero`,
  `table2_combinedCoupling_isEven`, `table2_all_derivedCouplings_close`.
- ``, ``: `table2_lambdaMax_and_freeEnergy`,
  `table2_eigenvector_eq`, `table2_perronRoot_eq`, `table2_tendsto_freeEnergy`,
  `table2_tendsto_freeEnergy_growingLattice`.

## Formalization Notes

None for Example 1 and Table 2.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Table 2 weights, encodings, and parameter tables (``) -/

section Table2Defs

/-- Half-profile weights $W_i = i + 1$ for $i = 0, \dots, 7$ (``). -/
def table2HalfWeights : Fin 8 → ℝ :=
  fun i ↦ (i.1 + 1 : ℝ)

lemma table2HalfWeights_def :
    table2HalfWeights = fun i : Fin 8 ↦ (i.1 + 1 : ℝ) := by
  ext i; rw [table2HalfWeights]

@[simp]
lemma table2HalfWeights_apply (i : Fin 8) :
    table2HalfWeights i = (i.1 + 1 : ℝ) := by
  rw [table2HalfWeights_def]

lemma table2HalfWeights_pos (i : Fin 8) : 0 < table2HalfWeights i := by
  rw [table2HalfWeights_apply]
  positivity

/-- Centrally symmetric 16-component eigenvector weights for Table 2
($W_0,\dots,W_7, W_7,\dots,W_0$). -/
def table2Weights : Fin 16 → ℝ :=
  cube3DEvenWeights table2HalfWeights

lemma table2Weights_def :
    table2Weights = cube3DEvenWeights table2HalfWeights := by
  rw [table2Weights]

@[simp]
lemma table2Weights_apply (i : Fin 16) :
    table2Weights i = cube3DEvenWeights table2HalfWeights i := by
  rw [table2Weights_def]

lemma table2Weights_pos (i : Fin 16) : 0 < table2Weights i :=
  cube3DEvenWeights_pos table2HalfWeights_pos i

private def t2WeightNat (i : ℕ) : ℕ :=
  if i < 8 then i + 1 else 16 - i

private lemma t2WeightNat_eq (i : Fin 16) : (t2WeightNat i.1 : ℝ) = table2Weights i := by
  simp only [table2Weights_apply, cube3DEvenWeights_def, table2HalfWeights_apply, t2WeightNat]
  split_ifs with hi
  · push_cast; rfl
  · have hle : i.1 ≤ 15 := Nat.lt_succ_iff.mp i.isLt
    have h16 : (16 - i.1 : ℕ) = 15 - i.1 + 1 := by omega
    rw [h16]; push_cast; rfl

/-- Equivalence between `cube3DEvenProfile ... table2HalfWeights` and
`cube3DProfile ... table2Weights`. -/
lemma table2Profile_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights =
      cube3DProfile L hL0 hL1 hL2 table2Weights := by
  rw [cube3DEvenProfile_def, table2Weights_def]

/-- The Table 2 profile is centrally symmetric under global spin reversal. -/
theorem table2Profile_isCentSymm (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    IsCentSymmProfile (cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights) :=
  cube3DEvenProfile_isCentSymm L hL0 hL1 hL2 table2HalfWeights

/-- Row index $\sum_{i \in S} 2^{6 - i} \in \{0, \dots, 127\}$ matching Table 2 ordering. -/
def table2RowIdx (S : Finset (Fin 7)) : ℕ :=
  ∑ i ∈ S, 2 ^ (6 - i.1)

lemma table2RowIdx_def (S : Finset (Fin 7)) :
    table2RowIdx S = ∑ i ∈ S, 2 ^ (6 - i.1) := by
  rw [table2RowIdx]

private lemma t2Sum_pow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma table2RowIdx_lt (S : Finset (Fin 7)) : table2RowIdx S < 128 := by
  rw [table2RowIdx_def]
  calc ∑ i ∈ S, 2 ^ (6 - i.1)
      ≤ ∑ i : Fin 7, 2 ^ (6 - i.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ ↦ Nat.zero_le _)
    _ = 127 := by decide
    _ < 128 := by decide

lemma table2RowIdx_pos {S : Finset (Fin 7)} (hS : S.Nonempty) : 0 < table2RowIdx S := by
  obtain ⟨i, hi⟩ := hS
  rw [table2RowIdx_def]
  exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)

private lemma t2Mem_iff_bit (S : Finset (Fin 7)) (j : Fin 7) :
    j ∈ S ↔ (table2RowIdx S / 2 ^ (6 - j.1)) % 2 = 1 := by
  let Shi := S.filter (fun i : Fin 7 ↦ i < j)
  let Seq := S.filter (fun i : Fin 7 ↦ i = j)
  let Slo := S.filter (fun i : Fin 7 ↦ j < i)
  have hpart : S = Shi ∪ (Seq ∪ Slo) := by
    ext i
    simp only [Shi, Seq, Slo, mem_union, mem_filter]
    constructor
    · intro hi
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact Or.inl ⟨hi, hlt⟩
      · exact Or.inr (Or.inl ⟨hi, heq⟩)
      · exact Or.inr (Or.inr ⟨hi, hgt⟩)
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hdisj1 : Disjoint Shi (Seq ∪ Slo) := by
    rw [disjoint_left]
    intro i hi1 hi2
    simp only [Shi, Seq, Slo, mem_union, mem_filter] at hi1 hi2
    rcases hi2 with ⟨_, rfl⟩ | ⟨_, hgt⟩
    · exact lt_irrefl _ hi1.2
    · exact lt_asymm hi1.2 hgt
  have hdisj2 : Disjoint Seq Slo := by
    rw [disjoint_left]
    intro i hi1 hi2
    simp only [Seq, Slo, mem_filter] at hi1 hi2
    rcases hi1 with ⟨_, rfl⟩
    exact lt_irrefl _ hi2.2
  have hdvd : 2 * 2 ^ (6 - j.1) ∣ ∑ i ∈ Shi, 2 ^ (6 - i.1) := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hij : i < j := (mem_filter.mp hi).2
    have hexp : 6 - j.1 + 1 ≤ 6 - i.1 := by have := Fin.lt_def.mp hij; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
    rw [hd, pow_add, pow_add, pow_one]
    exact ⟨2 ^ d, by ring⟩
  obtain ⟨Q, hQ⟩ := hdvd
  have hSeq : ∑ i ∈ Seq, 2 ^ (6 - i.1) = (if j ∈ S then 1 else 0) * 2 ^ (6 - j.1) := by
    by_cases hj : j ∈ S
    · have hset : Seq = {j} := by
        ext i; simp only [Seq, mem_filter, mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hj, h⟩⟩
      rw [hset, Finset.sum_singleton, ite_eq_left_iff.mpr (fun hc ↦ absurd hj hc), one_mul]
    · have hset : Seq = ∅ := by
        ext i; simp only [Seq, mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hi, rfl⟩; exact hj hi
      rw [hset, Finset.sum_empty, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hj), zero_mul]
  have hSlo : ∑ i ∈ Slo, 2 ^ (6 - i.1) < 2 ^ (6 - j.1) := by
    have hinj : Set.InjOn (fun i : Fin 7 ↦ 6 - i.1) (Slo : Set (Fin 7)) := by
      intro a _ b _ hab
      dsimp only at hab
      have ha : a.1 < 7 := a.isLt
      have hb : b.1 < 7 := b.isLt
      ext; omega
    have hsub : Slo.image (fun i : Fin 7 ↦ 6 - i.1) ⊆ Finset.range (6 - j.1) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      have hij : j < i := (mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by have := Fin.lt_def.mp hij; omega)
    have himg : ∑ i ∈ Slo, 2 ^ (6 - i.1) =
        ∑ k ∈ Slo.image (fun i : Fin 7 ↦ 6 - i.1), 2 ^ k := by
      rw [Finset.sum_image hinj]
    rw [himg]
    calc ∑ k ∈ Slo.image (fun i : Fin 7 ↦ 6 - i.1), 2 ^ k
        ≤ ∑ k ∈ Finset.range (6 - j.1), 2 ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      _ < 2 ^ (6 - j.1) := t2Sum_pow_lt (6 - j.1)
  have hrow : table2RowIdx S =
      ∑ i ∈ Slo, 2 ^ (6 - i.1) + (2 * Q + if j ∈ S then 1 else 0) * 2 ^ (6 - j.1) := by
    rw [table2RowIdx_def]
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, hQ, hSeq]
    ring
  have hpow_pos : 0 < 2 ^ (6 - j.1) := by positivity
  have hdiv : table2RowIdx S / 2 ^ (6 - j.1) = 2 * Q + if j ∈ S then 1 else 0 := by
    rw [hrow, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hSlo, zero_add]
  rw [hdiv, Nat.add_mod, Nat.mul_mod_right, zero_add]
  by_cases hj : j ∈ S <;> simp [hj]

private def t2IdxToSubset (idx : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun j : Fin 7 ↦ (idx / 2 ^ (6 - j.1)) % 2 = 1

private lemma t2IdxToSubset_rowIdx (S : Finset (Fin 7)) :
    t2IdxToSubset (table2RowIdx S) = S := by
  ext j
  simp only [t2IdxToSubset, mem_filter, mem_univ, true_and]
  exact (t2Mem_iff_bit S j).symm

private lemma t2RowIdx_bijective :
    Function.Bijective
      (fun S : Finset (Fin 7) ↦ (⟨table2RowIdx S, table2RowIdx_lt S⟩ : Fin 128)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro S₁ S₂ h
  have heq : table2RowIdx S₁ = table2RowIdx S₂ := congrArg Fin.val h
  rw [← t2IdxToSubset_rowIdx S₁, ← t2IdxToSubset_rowIdx S₂, heq]

/-- Decode `m : Fin 128` to a 7-bit spin configuration
$\sigma : \mathrm{Fin}\,7 \to \mathrm{Bool}$ by little-endian bits (`(m / 2 ^ j) % 2 == 1`). -/
def table2FinToSpin7 (m : Fin 128) : Fin 7 → Bool :=
  fun j ↦ (m.1 / 2 ^ j.1) % 2 == 1

lemma table2FinToSpin7_def (m : Fin 128) :
    table2FinToSpin7 m = fun j ↦ (m.1 / 2 ^ j.1) % 2 == 1 := by
  ext j; rw [table2FinToSpin7]

@[simp]
lemma table2FinToSpin7_apply (m : Fin 128) (j : Fin 7) :
    table2FinToSpin7 m j = ((m.1 / 2 ^ j.1) % 2 == 1) := by
  rw [table2FinToSpin7_def]

lemma table2FinToSpin7_127 :
    table2FinToSpin7 ⟨127, by decide⟩ = fun _ ↦ true := by
  ext j
  fin_cases j <;> decide

private lemma t2Spin7_nat_decode (m n : ℕ) :
    ∑ j ∈ Finset.range n, (if (m / 2 ^ j) % 2 == 1 then 1 else 0) * 2 ^ j = m % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hbit : (if (m / 2 ^ n) % 2 == 1 then 1 else 0) = (m / 2 ^ n) % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h | h <;> simp [h]
    rw [hbit, pow_succ]
    have hmod : (m % 2 ^ n + 2 ^ n * (m / 2 ^ n)) % (2 ^ n * 2) =
        m % 2 ^ n + (m / 2 ^ n) % 2 * 2 ^ n := by
      rw [Nat.mod_add_div, Nat.mod_mul, mul_comm ((m / 2 ^ n) % 2) (2 ^ n)]
    rw [← hmod, Nat.mod_add_div]

private lemma t2FinToSpin7_bijective : Function.Bijective table2FinToSpin7 := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro m₁ m₂ h
  have hsum : ∀ m : Fin 128,
      ∑ j : Fin 7, (if table2FinToSpin7 m j then 1 else 0) * 2 ^ j.1 = m.1 := by
    intro m
    simp only [table2FinToSpin7_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if (m.1 / 2 ^ j) % 2 == 1 then 1 else 0) * 2 ^ j) 7,
      t2Spin7_nat_decode m.1 7, show (2 ^ 7 : ℕ) = 128 from rfl, Nat.mod_eq_of_lt m.isLt]
  ext
  rw [← hsum m₁, ← hsum m₂, h]

private def t2KFreeArr : Array ℤ :=
    #[0, -533, -666, 0, 169, 0, 0, 358, -38, 0, 0, -855, 0, -173, 961, 0, -5, 0, 0, 436, 0,
      -396, 902, 0, 0, -618, 421, 0, 718, 0, 0, 726, -229, 0, 0, 912, 0, -701, 35, 0, 0, 811,
      322, 0, 673, 0, 0, 711, 0, -132, 547, 0, -338, 0, 0, -141, -277, 0, 0, -222, 0, 35, -810,
      0, -712, 0, 0, -58, 0, -352, 446, 0, 0, -271, -630, 0, 6, 0, 0, 548, 0, -377, -916, 0,
      -244, 0, 0, 376, 931, 0, 0, -561, 0, 323, 537, 0, 0, -918, -71, 0, -167, 0, 0, 658, -296,
      0, 0, -694, 0, -614, 21, 0, -76, 0, 0, 829, 0, 573, 97, 0, 0, 290, 161, 0, -645, 0, 0,
      574]

/-- Free boundary coupling parameters $K_{T \cup \{\omega^7\}}$ in Table 2
(``). -/
noncomputable def table2KFree (T : Finset (Fin 7)) : ℝ :=
  (t2KFreeArr[table2RowIdx T]! : ℝ) / 1000

lemma table2KFree_def (T : Finset (Fin 7)) :
    table2KFree T =
      ((#[0, -533, -666, 0, 169, 0, 0, 358, -38, 0, 0, -855, 0, -173, 961, 0, -5, 0, 0, 436, 0,
        -396, 902, 0, 0, -618, 421, 0, 718, 0, 0, 726, -229, 0, 0, 912, 0, -701, 35, 0, 0, 811,
        322, 0, 673, 0, 0, 711, 0, -132, 547, 0, -338, 0, 0, -141, -277, 0, 0, -222, 0, 35,
        -810, 0, -712, 0, 0, -58, 0, -352, 446, 0, 0, -271, -630, 0, 6, 0, 0, 548, 0, -377,
        -916, 0, -244, 0, 0, 376, 931, 0, 0, -561, 0, 323, 537, 0, 0, -918, -71, 0, -167, 0, 0,
        658, -296, 0, 0, -694, 0, -614, 21, 0, -76, 0, 0, 829, 0, 573, 97, 0, 0, 290, 161, 0,
        -645, 0, 0, 574] : Array ℤ)[table2RowIdx T]! : ℝ) / 1000 := by
  rw [table2KFree, t2KFreeArr]

private lemma t2KFree_eq_arr (T : Finset (Fin 7)) :
    table2KFree T = (t2KFreeArr[table2RowIdx T]! : ℝ) / 1000 := by
  rw [table2KFree]

private def t2KTabArr : Array ℤ :=
    #[0, 0, 0, -11955361081, 0, -562146987484, -96967600783, 0, 0, -427953554050, -76938164059,
      0, 324394377158, 0, 0, 313654916461, 0, -480347581396, 274036043739, 0, 406368117011, 0,
      0, 604766952407, 165441839964, 0, 0, -27989568441, 0, 631861607451, 402919149714, 0, 0,
      -62998113769, 420876617024, 0, 291322247779, 0, 0, -184583633798, 147645302717, 0, 0,
      70296374959, 0, -207232986725, 82781999276, 0, -102661035637, 0, 0, 74309123798, 0,
      -67189718198, 92130587872, 0, 0, -58819998844, 71580968072, 0, -501947937498, 0, 0,
      -330886336628, 0, -261549695481, 151963865704, 0, 134805759710, 0, 0, 140179562678,
      -193267159756, 0, 0, -368169038652, 0, 647698107704, 366504814660, 0, -757754596316, 0, 0,
      165682725282, 0, 122308936257, 85098077100, 0, 0, -544237144556, 76735321209, 0,
      85304214236, 0, 0, 197245979972, -200130357830, 0, 0, -42788834543, 0, -232788489289,
      668321942891, 0, 0, -535548941107, -81087609649, 0, -24674644802, 0, 0, 33959300411, 0,
      -141630091121, 470174443338, 0, -641411560156, 0, 0, 214733511320, 526732963138, 0, 0,
      91406492260, 0, 305316969256, 220271750679, 0]

/-- Tabulated derived couplings $K_S$ from Table 2 (``). -/
noncomputable def table2KTable (idx : ℕ) : ℝ :=
  (t2KTabArr[idx]! : ℝ) / 10 ^ 12

lemma table2KTable_def (idx : ℕ) :
    table2KTable idx =
      ((#[0, 0, 0, -11955361081, 0, -562146987484, -96967600783, 0, 0, -427953554050,
        -76938164059, 0, 324394377158, 0, 0, 313654916461, 0, -480347581396, 274036043739, 0,
        406368117011, 0, 0, 604766952407, 165441839964, 0, 0, -27989568441, 0, 631861607451,
        402919149714, 0, 0, -62998113769, 420876617024, 0, 291322247779, 0, 0, -184583633798,
        147645302717, 0, 0, 70296374959, 0, -207232986725, 82781999276, 0, -102661035637, 0, 0,
        74309123798, 0, -67189718198, 92130587872, 0, 0, -58819998844, 71580968072, 0,
        -501947937498, 0, 0, -330886336628, 0, -261549695481, 151963865704, 0, 134805759710, 0,
        0, 140179562678, -193267159756, 0, 0, -368169038652, 0, 647698107704, 366504814660, 0,
        -757754596316, 0, 0, 165682725282, 0, 122308936257, 85098077100, 0, 0, -544237144556,
        76735321209, 0, 85304214236, 0, 0, 197245979972, -200130357830, 0, 0, -42788834543, 0,
        -232788489289, 668321942891, 0, 0, -535548941107, -81087609649, 0, -24674644802, 0, 0,
        33959300411, 0, -141630091121, 470174443338, 0, -641411560156, 0, 0, 214733511320,
        526732963138, 0, 0, 91406492260, 0, 305316969256, 220271750679,
        0] : Array ℤ)[idx]! : ℝ) / 10 ^ 12 := by
  rw [table2KTable, t2KTabArr]

private lemma t2KTable_eq_arr (idx : ℕ) :
    table2KTable idx = (t2KTabArr[idx]! : ℝ) / 10 ^ 12 := by
  rw [table2KTable]

end Table2Defs

/-! ### 2. Even-spin parity and vanishing of odd-size derived couplings -/

section Table2Parity

private def t2Popcount (idx : ℕ) : ℕ :=
  (idx / 64) % 2 + (idx / 32) % 2 + (idx / 16) % 2 + (idx / 8) % 2 +
    (idx / 4) % 2 + (idx / 2) % 2 + idx % 2

private lemma t2Popcount_rowIdx (S : Finset (Fin 7)) :
    t2Popcount (table2RowIdx S) = S.card := by
  have hcard : S.card =
      ∑ j : Fin 7, if (table2RowIdx S / 2 ^ (6 - j.1)) % 2 = 1 then 1 else 0 := by
    rw [← Finset.sum_filter]
    have hfilt :
        (Finset.univ.filter fun j : Fin 7 ↦ (table2RowIdx S / 2 ^ (6 - j.1)) % 2 = 1) = S := by
      ext j; simp [t2Mem_iff_bit]
    rw [hfilt, Finset.card_eq_sum_ones]
  rw [hcard, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, t2Popcount]
  norm_num [Nat.div_one]
  have hb : ∀ k : ℕ, (if k % 2 = 1 then 1 else 0) = k % 2 := fun k ↦ by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
  simp_rw [hb]
  ring

private def t2CheckArrZeroOnParity (rem : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | idx, x :: xs =>
    (decide (t2Popcount idx % 2 = rem) || decide (x = 0)) &&
      t2CheckArrZeroOnParity rem (idx + 1) xs

private lemma t2Arr_getElem_eq_getD (a : Array ℤ) (i : ℕ) : a[i]! = a.toList.getD i 0 := by
  simp [Array.getElem!_eq_getD]

private lemma t2CheckArrZeroOnParity_spec (rem : ℕ) (xs : List ℤ) (i0 : ℕ)
    (h : t2CheckArrZeroOnParity rem i0 xs = true) :
    ∀ j < xs.length, t2Popcount (i0 + j) % 2 = rem ∨ xs.getD j 0 = 0 := by
  induction xs generalizing i0 with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    dsimp only [t2CheckArrZeroOnParity] at h
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
      have hres := ih (i0 + 1) h.2 j hj'
      rwa [show i0 + 1 + j = i0 + (j + 1) by omega] at hres

private lemma t2KFree_parity_ok :
    t2CheckArrZeroOnParity 1 0 t2KFreeArr.toList = true := by
  decide

private lemma t2KTab_parity_ok :
    t2CheckArrZeroOnParity 0 0 t2KTabArr.toList = true := by
  decide

/-- All 64 even-size `table2KFree` parameters equal $0$ (`IsEvenFreeCoupling table2KFree`). -/
theorem table2KFree_isEven : IsEvenFreeCoupling table2KFree := by
  rw [IsEvenFreeCoupling_def]
  intro T hTeven
  have hlen : t2KFreeArr.toList.length = 128 := by decide +kernel
  have hchk := t2CheckArrZeroOnParity_spec 1 t2KFreeArr.toList 0 t2KFree_parity_ok
    (table2RowIdx T) (hlen ▸ table2RowIdx_lt T)
  rw [zero_add] at hchk
  have hcard : t2Popcount (table2RowIdx T) % 2 = 0 := by
    rw [t2Popcount_rowIdx]; exact Nat.even_iff.mp hTeven
  rcases hchk with hodd | hk0
  · omega
  · rw [t2KFree_eq_arr, t2Arr_getElem_eq_getD, hk0]; simp

/-- Non-vacuity witness: standing hypotheses hold jointly on $\Pi_3$ at $L = (3, 2, 2)$ for
Table 2. -/
theorem table2_nonvacuous :
    let L : Fin 3 → ℕ := ![3, 2, 2]
    let ω := cube3DSupport L (by decide) (by decide) (by decide)
    let prof := cube3DEvenProfile L (by decide) (by decide) (by decide) table2HalfWeights
    ω.iMax < latticeSize L ∧ (∀ i, 0 < table2Weights i) ∧
      IsCentSymmProfile prof ∧ IsEvenFreeCoupling table2KFree :=
  ⟨cube3DSupport_iMax_lt_latticeSize ![3, 2, 2] (by decide) (by decide) (by decide),
    table2Weights_pos, table2Profile_isCentSymm ![3, 2, 2] (by decide) (by decide) (by decide),
    table2KFree_isEven⟩

/-- All 64 odd-size derived couplings vanish identically (``). -/
theorem table2_odd_derivedCouplings_eq_zero (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) {S : NonemptySubset 7} (hodd : Odd S.1.card) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
      (cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights) table2KFree S = 0 :=
  cube3D_even_odd_eq_zero L hL0 hL1 hL2 table2HalfWeights table2KFree_isEven hodd

/-- All 64 odd-size rows of `table2KTable` are identically $0$. -/
theorem table2KTable_odd_eq_zero {S : NonemptySubset 7} (hodd : Odd S.1.card) :
    table2KTable (table2RowIdx S.1) = 0 := by
  have hlen : t2KTabArr.toList.length = 128 := by decide +kernel
  have hchk := t2CheckArrZeroOnParity_spec 0 t2KTabArr.toList 0 t2KTab_parity_ok
    (table2RowIdx S.1) (hlen ▸ table2RowIdx_lt S.1)
  rw [zero_add] at hchk
  have hcard : t2Popcount (table2RowIdx S.1) % 2 = 1 := by
    rw [t2Popcount_rowIdx]; exact Nat.odd_iff.mp hodd
  rcases hchk with hev | hk0
  · omega
  · rw [t2KTable_eq_arr, t2Arr_getElem_eq_getD, hk0]; simp

/-- Combined Table 2 Hamiltonian couplings satisfy `IsEvenSpinCoupling`. -/
theorem table2_combinedCoupling_isEven (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    IsEvenSpinCoupling (combinedCoupling table2KFree (disorderDerivedCoupling
      (cube3DSupport L hL0 hL1 hL2)
      (cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights) table2KFree)) :=
  cube3D_even_combinedCoupling_isEven L hL0 hL1 hL2 table2HalfWeights table2KFree_isEven

end Table2Parity

/-! ### 3. Stage A: `E_int` and logarithmic Boltzmann-sum interval checks -/

section Table2StageA

private def t2EIntArr : Array ℤ :=
    #[-1371, -3835, 465, -887, 4065, -5887, 4041, 9625, 2759, 1575, 4435, -5261, 1863, 6071,
      -5473, -1433, 8361, -2651, 10353, 4429, 4649, -1123, -459, 3697, -1873, -5605, -481, 1875,
      -253, 1511, 423, 4763, 8537, 805, -1343, 4637, 2149, -4295, -1311, -6195, 7827, 1023,
      -1709, -5417, 1715, -2297, -3801, 571, -5727, 4049, -6291, -427, -3175, -4727, 1921,
      -3807, 5343, -4833, -3253, 1707, 3403, 6331, 4051, 283, -283, -4051, -6331, -3403, -1707,
      3253, 4833, -5343, 3807, -1921, 4727, 3175, 427, 6291, -4049, 5727, -571, 3801, 2297,
      -1715, 5417, 1709, -1023, -7827, 6195, 1311, 4295, -2149, -4637, 1343, -805, -8537, -4763,
      -423, -1511, 253, -1875, 481, 5605, 1873, -3697, 459, 1123, -4649, -4429, -10353, 2651,
      -8361, 1433, 5473, -6071, -1863, 5261, -4435, -1575, -2759, -9625, -4041, 5887, -4065,
      887, -465, 3835, 1371]

private def t2LogSLoArr : Array ℤ :=
    #[178676566279557, 383872599245037, 251772627318218, 204625922365760, 614447836202705,
      588706161598239, 598699844581768, 1157091015030201, 455276439185431, 338795922149586,
      604455034018399, 664732803213136, 366673201115174, 786276213464911, 685931639636212,
      288803440654582, 1044044154851324, 269007932389391, 1229891014934599, 637495078801764,
      672845299252213, 173633166545314, 202661919992936, 564308582828060, 301775515227035,
      670363936457263, 225775400279118, 350307731117239, 214270469379946, 332681954691414,
      232756898143065, 637249625534361, 992329440917792, 241432552019346, 316826823044073,
      573579993592615, 355214622164034, 590458666623982, 313844384199508, 798676154921649,
      852014773726107, 208934943538268, 379253041150608, 749644400637413, 251552452448632,
      424579521982039, 588050397117242, 183891620012667, 733644639796752, 543567447239823,
      808276118585711, 241173601241918, 478583433469154, 633650061081706, 306161884295417,
      559900618575579, 603622719711231, 677892826402283, 533262832992952, 194070707742389,
      410001458626354, 702415827304636, 405342052948524, 199541617458041, 199541617458041,
      405342052948524, 702415827304636, 410001458626354, 194070707742389, 533262832992952,
      677892826402283, 603622719711231, 559900618575579, 306161884295417, 633650061081706,
      478583433469154, 241173601241918, 808276118585711, 543567447239823, 733644639796752,
      183891620012667, 588050397117242, 424579521982039, 251552452448632, 749644400637413,
      379253041150608, 208934943538268, 852014773726107, 798676154921649, 313844384199508,
      590458666623982, 355214622164034, 573579993592615, 316826823044073, 241432552019346,
      992329440917792, 637249625534361, 232756898143065, 332681954691414, 214270469379946,
      350307731117239, 225775400279118, 670363936457263, 301775515227035, 564308582828060,
      202661919992936, 173633166545314, 672845299252213, 637495078801764, 1229891014934599,
      269007932389391, 1044044154851324, 288803440654582, 685931639636212, 786276213464911,
      366673201115174, 664732803213136, 604455034018399, 338795922149586, 455276439185431,
      1157091015030201, 598699844581768, 588706161598239, 614447836202705, 204625922365760,
      251772627318218, 383872599245037, 178676566279557]

private def t2LogSHiArr : Array ℤ :=
    #[178676566279559, 383872599245039, 251772627318220, 204625922365762, 614447836202707,
      588706161598241, 598699844581770, 1157091015030203, 455276439185433, 338795922149588,
      604455034018401, 664732803213138, 366673201115176, 786276213464913, 685931639636214,
      288803440654584, 1044044154851326, 269007932389393, 1229891014934601, 637495078801766,
      672845299252215, 173633166545316, 202661919992938, 564308582828062, 301775515227037,
      670363936457265, 225775400279120, 350307731117241, 214270469379948, 332681954691416,
      232756898143067, 637249625534363, 992329440917794, 241432552019348, 316826823044075,
      573579993592617, 355214622164036, 590458666623984, 313844384199510, 798676154921651,
      852014773726109, 208934943538270, 379253041150610, 749644400637415, 251552452448634,
      424579521982041, 588050397117244, 183891620012669, 733644639796754, 543567447239825,
      808276118585713, 241173601241920, 478583433469156, 633650061081708, 306161884295419,
      559900618575581, 603622719711233, 677892826402285, 533262832992954, 194070707742391,
      410001458626356, 702415827304638, 405342052948526, 199541617458043, 199541617458043,
      405342052948526, 702415827304638, 410001458626356, 194070707742391, 533262832992954,
      677892826402285, 603622719711233, 559900618575581, 306161884295419, 633650061081708,
      478583433469156, 241173601241920, 808276118585713, 543567447239825, 733644639796754,
      183891620012669, 588050397117244, 424579521982041, 251552452448634, 749644400637415,
      379253041150610, 208934943538270, 852014773726109, 798676154921651, 313844384199510,
      590458666623984, 355214622164036, 573579993592617, 316826823044075, 241432552019348,
      992329440917794, 637249625534363, 232756898143067, 332681954691416, 214270469379948,
      350307731117241, 225775400279120, 670363936457265, 301775515227037, 564308582828062,
      202661919992938, 173633166545316, 672845299252215, 637495078801766, 1229891014934601,
      269007932389393, 1044044154851326, 288803440654584, 685931639636214, 786276213464913,
      366673201115176, 664732803213138, 604455034018401, 338795922149588, 455276439185433,
      1157091015030203, 598699844581770, 588706161598241, 614447836202707, 204625922365762,
      251772627318220, 383872599245039, 178676566279559]

private def w8LogLo : Array ℤ :=
    #[0, 69314718055994, 109861228866810, 138629436111988, 160943791243409, 179175946922805,
      194591014905530, 207944154167983]

private def w8LogHi : Array ℤ :=
    #[0, 69314718055996, 109861228866812, 138629436111990, 160943791243411, 179175946922807,
      194591014905532, 207944154167985]

private def t2BitSpin (m i : ℕ) : ℤ :=
  if (m / 2 ^ i) % 2 = 1 then 1 else -1

private def t2SubsetSpinProd (idx m : ℕ) : ℤ :=
  (if (idx / 64) % 2 = 1 then t2BitSpin m 0 else 1) *
  (if (idx / 32) % 2 = 1 then t2BitSpin m 1 else 1) *
  (if (idx / 16) % 2 = 1 then t2BitSpin m 2 else 1) *
  (if (idx / 8) % 2 = 1 then t2BitSpin m 3 else 1) *
  (if (idx / 4) % 2 = 1 then t2BitSpin m 4 else 1) *
  (if (idx / 2) % 2 = 1 then t2BitSpin m 5 else 1) *
  (if idx % 2 = 1 then t2BitSpin m 6 else 1)

private lemma t2BitSpin_pm1 (m i : ℕ) : t2BitSpin m i = 1 ∨ t2BitSpin m i = -1 := by
  rw [t2BitSpin]; split_ifs <;> simp

private lemma t2SubsetSpinProd_pm1 (idx m : ℕ) :
    t2SubsetSpinProd idx m = 1 ∨ t2SubsetSpinProd idx m = -1 := by
  have hm : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → a * b = 1 ∨ a * b = -1 := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  have hf : ∀ (P : Prop) [Decidable P] (i : ℕ),
      (if P then t2BitSpin m i else 1) = 1 ∨ (if P then t2BitSpin m i else 1) = -1 := by
    intro P _ i; split_ifs; exacts [t2BitSpin_pm1 m i, Or.inl rfl]
  rw [t2SubsetSpinProd]
  exact hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hm _ _ (hf _ 0) (hf _ 1)) (hf _ 2))
    (hf _ 3)) (hf _ 4)) (hf _ 5)) (hf _ 6)

private lemma t2SubsetSpinProd_cast_eq (S : Finset (Fin 7)) (m : Fin 128) :
    (t2SubsetSpinProd (table2RowIdx S) m.1 : ℝ) = isingSpinProd S (table2FinToSpin7 m) := by
  have hprod : isingSpinProd S (table2FinToSpin7 m) =
      ∏ j : Fin 7, if j ∈ S then isingSpin (table2FinToSpin7 m j) else 1 := by
    rw [isingSpinProd_def, ← Finset.prod_filter]
    congr 1; ext j; simp
  have hterm : ∀ j : Fin 7,
      (if j ∈ S then isingSpin (table2FinToSpin7 m j) else 1) =
        if (table2RowIdx S / 2 ^ (6 - j.1)) % 2 = 1 then
          (t2BitSpin m.1 j.1 : ℝ) else 1 := fun j ↦ by
    by_cases hj : j ∈ S
    · have hb : (table2RowIdx S / 2 ^ (6 - j.1)) % 2 = 1 := (t2Mem_iff_bit S j).mp hj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
        table2FinToSpin7_apply, t2BitSpin]
      rcases Nat.mod_two_eq_zero_or_one (m.1 / 2 ^ j.1) with h | h <;> simp [h]
    · have hb : (table2RowIdx S / 2 ^ (6 - j.1)) % 2 ≠ 1 :=
        fun h ↦ hj ((t2Mem_iff_bit S j).mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
  rw [hprod, Finset.prod_congr rfl fun j _ ↦ hterm j, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [Fin.val_zero, Fin.val_succ, t2SubsetSpinProd, Int.cast_mul, Int.cast_ite,
    Int.cast_one, mul_assoc]
  norm_num [Nat.div_one]

private def t2EIntAux (m : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, c :: cs =>
    (if c = 0 then 0 else c * t2SubsetSpinProd k m) + t2EIntAux m (k + 1) cs

private lemma t2EIntAux_eq_sum (m i : ℕ) (l : List ℤ) :
    t2EIntAux m i l = ∑ j ∈ Finset.range l.length, l.getD j 0 * t2SubsetSpinProd (i + j) m := by
  induction l generalizing i with
  | nil => simp [t2EIntAux]
  | cons c cs ih =>
    rw [t2EIntAux, List.length_cons, Finset.sum_range_succ', ih (i + 1)]
    have h0 : (c :: cs).getD 0 0 = c := rfl
    have htail : ∑ j ∈ Finset.range cs.length,
        (c :: cs).getD (j + 1) 0 * t2SubsetSpinProd (i + (j + 1)) m =
        ∑ j ∈ Finset.range cs.length, cs.getD j 0 * t2SubsetSpinProd (i + 1 + j) m := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (c :: cs).getD (j + 1) 0 = cs.getD j 0 := rfl
      rw [hj, show i + (j + 1) = i + 1 + j by omega]
    rw [add_zero, h0, htail]
    by_cases hc : c = 0
    · simp [hc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), add_comm]

private def t2OkEInt (m : ℕ) : Bool :=
  decide (t2EIntAux m 0 t2KFreeArr.toList = t2EIntArr[m]!)

private lemma t2EInt_check : checkPow2 t2OkEInt 7 0 = true := by
  decide +kernel

private lemma t2EInt_eq (m : Fin 128) :
    freeBoundaryEnergy table2KFree (table2FinToSpin7 m) true =
      (t2EIntArr[m.1]! : ℝ) / 1000 := by
  rw [freeBoundaryEnergy_def, isingSpin_true]
  simp_rw [mul_one]
  let f : Finset (Fin 7) → Fin 128 := fun T ↦ ⟨table2RowIdx T, table2RowIdx_lt T⟩
  rw [Fintype.sum_bijective f t2RowIdx_bijective
    (fun T ↦ table2KFree T * isingSpinProd T (table2FinToSpin7 m))
    (fun idx ↦ ((t2KFreeArr[idx.1]! * t2SubsetSpinProd idx.1 m.1 : ℤ) : ℝ) / 1000)
    (fun T ↦ by
      rw [t2KFree_eq_arr, ← t2SubsetSpinProd_cast_eq T m]; push_cast; ring)]
  rw [← Finset.sum_div]
  have hlen : t2KFreeArr.toList.length = 128 := by decide +kernel
  have hsum_int :
      (∑ idx : Fin 128, t2KFreeArr[idx.1]! * t2SubsetSpinProd idx.1 m.1) = t2EIntArr[m.1]! := by
    have h1 : (∑ idx : Fin 128, t2KFreeArr[idx.1]! * t2SubsetSpinProd idx.1 m.1) =
        ∑ j ∈ Finset.range t2KFreeArr.toList.length,
          t2KFreeArr.toList.getD j 0 * t2SubsetSpinProd (0 + j) m.1 := by
      rw [hlen, ← Fin.sum_univ_eq_sum_range
        (fun j ↦ t2KFreeArr.toList.getD j 0 * t2SubsetSpinProd (0 + j) m.1) 128]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [t2Arr_getElem_eq_getD, zero_add]
    rw [h1, ← t2EIntAux_eq_sum m.1 0 t2KFreeArr.toList]
    exact of_decide_eq_true (forall_fin_pow2_of_checkPow2 7 t2OkEInt t2EInt_check m)
  rw [show (∑ idx : Fin 128, ((t2KFreeArr[idx.1]! * t2SubsetSpinProd idx.1 m.1 : ℤ) : ℝ)) =
      ((∑ idx : Fin 128, t2KFreeArr[idx.1]! * t2SubsetSpinProd idx.1 m.1 : ℤ) : ℝ) by
        push_cast; rfl,
    hsum_int]

private def t2WIdxShift (m : ℕ) (b6 : Bool) : ℕ :=
  (if (m / 2) % 2 = 1 then 0 else 1) +
  2 * (if (m / 8) % 2 = 1 then 0 else 1) +
  4 * (if (m / 32) % 2 = 1 then 0 else 1) +
  8 * (if b6 then 0 else 1)

private def t2WIdxCurr (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 0 else 1) +
  2 * (if (m / 4) % 2 = 1 then 0 else 1) +
  4 * (if (m / 16) % 2 = 1 then 0 else 1) +
  8 * (if (m / 64) % 2 = 1 then 0 else 1)

private def t2Scale14 : ℤ := 100000000000000

private def t2ExpIvlZero : ℕ × ℕ := expIvlQ 0 1

private def t2OkLogS (m : ℕ) : Bool :=
  let u1 := t2WeightNat (t2WIdxShift m true)
  let u2 := t2WeightNat (t2WIdxShift m false)
  let e := t2EIntArr[m]!
  let ivPos := expIvlQ e 1000
  let ivNeg := expIvlQ (-e) 1000
  let ivLo := expIvlQ t2LogSLoArr[m]! t2Scale14
  let ivHi := expIvlQ t2LogSHiArr[m]! t2Scale14
  decide (ivLo.2 ≤ u1 * ivPos.1 + u2 * ivNeg.1) &&
    decide (u1 * ivPos.2 + u2 * ivNeg.2 ≤ ivHi.1)

private def t2OkW8Log (k : ℕ) : Bool :=
  if k = 0 then decide (w8LogLo[0]! = 0 ∧ w8LogHi[0]! = 0)
  else
    let ivLo := expIvlQ w8LogLo[k]! t2Scale14
    let ivHi := expIvlQ w8LogHi[k]! t2Scale14
    decide (ivLo.2 ≤ (k + 1) * t2ExpIvlZero.1) &&
      decide ((k + 1) * t2ExpIvlZero.2 ≤ ivHi.1)

private lemma t2LogS_check : checkPow2 t2OkLogS 7 0 = true := by
  decide +kernel

private lemma t2W8Log_check : checkPow2 t2OkW8Log 3 0 = true := by
  decide

private lemma t2LogS_bounds (m : Fin 128) :
    let σ := table2FinToSpin7 m
    let S := ∑ σ7 : Bool,
      Real.exp (freeBoundaryEnergy table2KFree σ σ7) *
        table2Weights (cube3DBitIdx (σ 1) (σ 3) (σ 5) σ7)
    (t2LogSLoArr[m.1]! : ℝ) / 10 ^ 14 ≤ Real.log S ∧
      Real.log S ≤ (t2LogSHiArr[m.1]! : ℝ) / 10 ^ 14 := by
  intro σ S
  have hfreeT : freeBoundaryEnergy table2KFree σ true = (t2EIntArr[m.1]! : ℝ) / 1000 :=
    t2EInt_eq m
  have hfreeF : freeBoundaryEnergy table2KFree σ false = (-t2EIntArr[m.1]! : ℝ) / 1000 := by
    have hneg : freeBoundaryEnergy table2KFree σ false =
        -freeBoundaryEnergy table2KFree σ true := by
      simp only [freeBoundaryEnergy_def, isingSpin_false, isingSpin_true]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ ↦ by ring
    rw [hneg, hfreeT]; ring
  have hwT : table2Weights (cube3DBitIdx (σ 1) (σ 3) (σ 5) true) =
      (t2WeightNat (t2WIdxShift m.1 true) : ℝ) := by
    rw [← t2WeightNat_eq]
    congr 1
    simp only [cube3DBitIdx_def, t2WIdxShift, σ, table2FinToSpin7_apply]
    norm_num
  have hwF : table2Weights (cube3DBitIdx (σ 1) (σ 3) (σ 5) false) =
      (t2WeightNat (t2WIdxShift m.1 false) : ℝ) := by
    rw [← t2WeightNat_eq]
    congr 1
    simp only [cube3DBitIdx_def, t2WIdxShift, σ, table2FinToSpin7_apply]
    norm_num
  have hS_eq : S =
      ((t2WeightNat (t2WIdxShift m.1 true) : ℝ) / (1 : ℕ)) *
          Real.exp ((t2EIntArr[m.1]! : ℝ) / (1000 : ℤ)) +
        ((t2WeightNat (t2WIdxShift m.1 false) : ℝ) / (1 : ℕ)) *
          Real.exp ((-t2EIntArr[m.1]! : ℝ) / (1000 : ℤ)) := by
    dsimp only [S]
    rw [Fintype.sum_bool, hfreeT, hfreeF, hwT, hwF]
    simp only [Nat.cast_one, div_one]
    push_cast; ring
  have hchk := forall_fin_pow2_of_checkPow2 7 t2OkLogS t2LogS_check m
  rw [t2OkLogS, Bool.and_eq_true] at hchk
  have hu1 : 0 < t2WeightNat (t2WIdxShift m.1 true) := by
    dsimp only [t2WeightNat, t2WIdxShift]; split_ifs <;> omega
  have hb := @log_two_exp_sum_mem_Icc_of_ivl (t2EIntArr[m.1]!) (-t2EIntArr[m.1]!) 1000
    (t2WeightNat (t2WIdxShift m.1 true)) (t2WeightNat (t2WIdxShift m.1 false)) 1
    (t2LogSLoArr[m.1]!) (t2LogSHiArr[m.1]!) t2Scale14 (by decide) (by decide) (by decide)
    (Or.inl hu1) (by simpa [mul_one] using of_decide_eq_true hchk.1)
    (by simpa [mul_one] using of_decide_eq_true hchk.2)
  rw [hS_eq]
  norm_num [t2Scale14] at hb ⊢
  exact hb

private lemma t2W8Log_bounds (k : Fin 8) :
    (w8LogLo[k.1]! : ℝ) / 10 ^ 14 ≤ Real.log ((k.1 + 1 : ℕ) : ℝ) ∧
      Real.log ((k.1 + 1 : ℕ) : ℝ) ≤ (w8LogHi[k.1]! : ℝ) / 10 ^ 14 := by
  have hchk := forall_fin_pow2_of_checkPow2 3 t2OkW8Log t2W8Log_check k
  by_cases hk0 : k.1 = 0
  · rw [t2OkW8Log, ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)] at hchk
    have hp := of_decide_eq_true hchk
    rw [hk0, hp.1, hp.2]
    norm_num [Real.log_one]
  · rw [t2OkW8Log, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), Bool.and_eq_true] at hchk
    have hb := @log_two_exp_sum_mem_Icc_of_ivl 0 0 1 (k.1 + 1) 0 1 (w8LogLo[k.1]!)
      (w8LogHi[k.1]!) t2Scale14 (by decide) (by decide) (by decide)
      (Or.inl (Nat.succ_pos _))
      (by simpa [mul_one, zero_mul, add_zero, t2ExpIvlZero] using of_decide_eq_true hchk.1)
      (by simpa [mul_one, zero_mul, add_zero, t2ExpIvlZero] using of_decide_eq_true hchk.2)
    have harg : ((k.1 + 1 : ℕ) : ℝ) / (1 : ℕ) * Real.exp ((0 : ℤ) / (1 : ℤ)) +
        ((0 : ℕ) : ℝ) / (1 : ℕ) * Real.exp ((0 : ℤ) / (1 : ℤ)) = ((k.1 + 1 : ℕ) : ℝ) := by
      simp
    rw [harg] at hb
    norm_num [t2Scale14] at hb ⊢
    exact hb

private def t2ALo (m : ℕ) : ℤ :=
  t2LogSLoArr[m]! - t2LogSHiArr[127]! - w8LogHi[t2WeightNat (t2WIdxCurr m) - 1]!

private def t2AHi (m : ℕ) : ℤ :=
  t2LogSHiArr[m]! - t2LogSLoArr[127]! - w8LogLo[t2WeightNat (t2WIdxCurr m) - 1]!

private lemma table2_rhsVec_bounds (m : Fin 128) :
    (t2ALo m.1 : ℝ) / 10 ^ 14 ≤
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 m) ∧
      cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 m) ≤
        (t2AHi m.1 : ℝ) / 10 ^ 14 := by
  have hm := t2LogS_bounds m
  have h127 := t2LogS_bounds ⟨127, by decide⟩
  rw [table2FinToSpin7_127] at h127
  have hw_bnd : 1 ≤ t2WeightNat (t2WIdxCurr m.1) ∧ t2WeightNat (t2WIdxCurr m.1) ≤ 8 := by
    dsimp only [t2WeightNat, t2WIdxCurr]
    split_ifs <;> omega
  let wk : Fin 8 := ⟨t2WeightNat (t2WIdxCurr m.1) - 1, by omega⟩
  have hwk := t2W8Log_bounds wk
  have hw_cast : ((wk.1 + 1 : ℕ) : ℝ) =
      table2Weights (cube3DBitIdx (table2FinToSpin7 m 0) (table2FinToSpin7 m 2)
        (table2FinToSpin7 m 4) (table2FinToSpin7 m 6)) := by
    have heq : wk.1 + 1 = t2WeightNat (t2WIdxCurr m.1) := by dsimp [wk]; omega
    rw [heq, ← t2WeightNat_eq]
    congr 1
    simp only [cube3DBitIdx_def, t2WIdxCurr, table2FinToSpin7_apply]
    norm_num [Nat.div_one]
  rw [hw_cast] at hwk
  have hw0 : table2Weights 0 = 1 := by
    simp only [table2Weights_apply, cube3DEvenWeights_def, table2HalfWeights_apply]; norm_num
  rw [cube3DRhsVec_def, hw0, Real.log_one, add_zero]
  dsimp only [t2ALo, t2AHi]
  push_cast
  have hwk_idx : wk.1 = t2WeightNat (t2WIdxCurr m.1) - 1 := rfl
  rw [hwk_idx] at hwk
  constructor <;> linarith [hm.1, hm.2, h127.1, h127.2, hwk.1, hwk.2]

end Table2StageA

/-! ### 4. Stage B: Walsh–Hadamard sum certification for Table 2 (``) -/

section Table2StageB

private def t2AIvlListAux : ℕ → ℕ → List (ℤ × ℤ)
  | _, 0 => []
  | m, k + 1 => (t2ALo m, t2AHi m) :: t2AIvlListAux (m + 1) k

private def t2AIvlList127 : List (ℤ × ℤ) := t2AIvlListAux 0 127

private lemma t2AIvlListAux_length (m k : ℕ) : (t2AIvlListAux m k).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [t2AIvlListAux, ih]

private lemma t2AIvlListAux_getElem (m k j : ℕ) (hj : j < k) :
    (t2AIvlListAux m k)[j]! = (t2ALo (m + j), t2AHi (m + j)) := by
  induction k generalizing m j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [t2AIvlListAux]
    | succ j =>
      have h := ih (m + 1) j (Nat.lt_of_succ_lt_succ hj)
      have h1 : (t2AIvlListAux m (k + 1))[j + 1]! = (t2AIvlListAux (m + 1) k)[j]! := rfl
      rw [h1, h, show m + 1 + j = m + (j + 1) by omega]

private lemma t2AIvlList127_getElem (m : Fin 127) :
    t2AIvlList127[m.1]! = (t2ALo m.1, t2AHi m.1) := by
  have h := t2AIvlListAux_getElem 0 127 m.1 m.isLt
  rw [zero_add] at h
  exact h

private def t2WhSumAux (idx : ℕ) : ℕ → List (ℤ × ℤ) → ℤ × ℤ
  | _, [] => (0, 0)
  | m, p :: ps =>
    let rest := t2WhSumAux idx (m + 1) ps
    if t2SubsetSpinProd idx m = 1 then (-p.2 + rest.1, -p.1 + rest.2)
    else (p.1 + rest.1, p.2 + rest.2)

private lemma t2WhSumAux_eq_sum (idx i : ℕ) (l : List (ℤ × ℤ)) :
    (t2WhSumAux idx i l).1 =
        (∑ j ∈ Finset.range l.length,
          if t2SubsetSpinProd idx (i + j) = 1 then -l[j]!.2 else l[j]!.1) ∧
      (t2WhSumAux idx i l).2 =
        (∑ j ∈ Finset.range l.length,
          if t2SubsetSpinProd idx (i + j) = 1 then -l[j]!.1 else l[j]!.2) := by
  induction l generalizing i with
  | nil => simp [t2WhSumAux]
  | cons p ps ih =>
    rcases ih (i + 1) with ⟨ih1, ih2⟩
    rw [t2WhSumAux, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (p :: ps)[0]! = p := rfl
    have htail1 : ∑ j ∈ Finset.range ps.length,
        (if t2SubsetSpinProd idx (i + (j + 1)) = 1 then -(p :: ps)[j + 1]!.2
          else (p :: ps)[j + 1]!.1) =
        ∑ j ∈ Finset.range ps.length,
          (if t2SubsetSpinProd idx (i + 1 + j) = 1 then -ps[j]!.2 else ps[j]!.1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (p :: ps)[j + 1]! = ps[j]! := rfl
      rw [hj, show i + (j + 1) = i + 1 + j by omega]
    have htail2 : ∑ j ∈ Finset.range ps.length,
        (if t2SubsetSpinProd idx (i + (j + 1)) = 1 then -(p :: ps)[j + 1]!.1
          else (p :: ps)[j + 1]!.2) =
        ∑ j ∈ Finset.range ps.length,
          (if t2SubsetSpinProd idx (i + 1 + j) = 1 then -ps[j]!.1 else ps[j]!.2) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (p :: ps)[j + 1]! = ps[j]! := rfl
      rw [hj, show i + (j + 1) = i + 1 + j by omega]
    rw [add_zero, h0, htail1, htail2, ← ih1, ← ih2]
    split_ifs <;> exact ⟨add_comm _ _, add_comm _ _⟩

private def t2OkDerived (idx : ℕ) : Bool :=
  if idx = 0 then true
  else
    let p := t2WhSumAux idx 0 t2AIvlList127
    let kt := 12800 * t2KTabArr[idx]!
    decide (Int.natAbs (p.1 - kt) ≤ 12800) &&
      decide (Int.natAbs (p.2 - kt) ≤ 12800)

private lemma t2WhCheck_ok : checkPow2 t2OkDerived 7 0 = true := by
  decide +kernel

private lemma t2DerivedCoupling_eq_fin127_sum (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (S : NonemptySubset 7) :
    disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights) table2KFree S =
      -(∑ m : Fin 127,
        isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
          cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) /
        (2 : ℝ) ^ 7 := by
  rw [table2Profile_eq, cube3D_disorderDerivedCoupling_eq]
  congr 2
  have hfull :
      (∑ σ : NonAllTrueBool 7,
        isingSpinProd S.1 σ.1 * cube3DRhsVec table2Weights table2KFree σ.1) =
      ∑ σ : Fin 7 → Bool,
        isingSpinProd S.1 σ * cube3DRhsVec table2Weights table2KFree σ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin 7 → Bool ↦ σ ≠ fun _ ↦ true)
      (fun σ ↦ isingSpinProd S.1 σ * cube3DRhsVec table2Weights table2KFree σ)]
    have hzero :
        ∑ σ : { σ : Fin 7 → Bool // ¬(σ ≠ fun _ ↦ true) },
          isingSpinProd S.1 σ.1 * cube3DRhsVec table2Weights table2KFree σ.1 = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [not_not.mp σ.2,
        ← cube3D_rhsVec_eq L hL0 hL1 hL2 table2Weights table2KFree (fun _ ↦ true),
        rhsVec_all_true, mul_zero]
    rw [hzero, add_zero]
  rw [hfull, ← Fintype.sum_bijective table2FinToSpin7 t2FinToSpin7_bijective
    (fun m : Fin 128 ↦ isingSpinProd S.1 (table2FinToSpin7 m) *
      cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 m))
    (fun σ : Fin 7 → Bool ↦ isingSpinProd S.1 σ *
      cube3DRhsVec table2Weights table2KFree σ) (fun _ ↦ rfl),
    Fin.sum_univ_castSucc]
  have h127 :
      isingSpinProd S.1 (table2FinToSpin7 (Fin.last 127)) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 (Fin.last 127)) = 0 := by
    have hlast : Fin.last 127 = (⟨127, by decide⟩ : Fin 128) := rfl
    rw [hlast, table2FinToSpin7_127,
      ← cube3D_rhsVec_eq L hL0 hL1 hL2 table2Weights table2KFree (fun _ ↦ true),
      rhsVec_all_true, mul_zero]
  rw [h127, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ rfl

/-- All 127 derived couplings in Table 2 match `table2KTable` to within `≤ 1 / 10 ^ 12`
(``). -/
theorem table2_all_derivedCouplings_close (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) (S : NonemptySubset 7) :
    |disorderDerivedCoupling (cube3DSupport L hL0 hL1 hL2)
        (cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights) table2KFree S -
      table2KTable (table2RowIdx S.1)| ≤ 1 / 10 ^ 12 := by
  let idx : Fin 128 := ⟨table2RowIdx S.1, table2RowIdx_lt S.1⟩
  have hpos : idx.1 ≠ 0 := (table2RowIdx_pos S.2).ne'
  have hchk := forall_fin_pow2_of_checkPow2 7 t2OkDerived t2WhCheck_ok idx
  rw [t2OkDerived, ite_eq_right_iff.mpr (fun h ↦ absurd h hpos), Bool.and_eq_true] at hchk
  have h1 : Int.natAbs ((t2WhSumAux idx.1 0 t2AIvlList127).1 - 12800 * t2KTabArr[idx.1]!) ≤
      12800 := of_decide_eq_true hchk.1
  have h2 : Int.natAbs ((t2WhSumAux idx.1 0 t2AIvlList127).2 - 12800 * t2KTabArr[idx.1]!) ≤
      12800 := of_decide_eq_true hchk.2
  have hterm : ∀ m : Fin 127,
      ((if t2SubsetSpinProd idx.1 m.1 = 1 then -t2AHi m.1 else t2ALo m.1 : ℤ) : ℝ) / 10 ^ 14 ≤
          -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
            cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) ∧
        -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
            cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) ≤
          ((if t2SubsetSpinProd idx.1 m.1 = 1 then -t2ALo m.1 else t2AHi m.1 : ℤ) : ℝ) /
            10 ^ 14 := fun m ↦ by
    have hsp : isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) =
        (t2SubsetSpinProd idx.1 m.1 : ℝ) :=
      (t2SubsetSpinProd_cast_eq S.1 ⟨m.1, by omega⟩).symm
    have hA := table2_rhsVec_bounds ⟨m.1, by omega⟩
    rw [hsp]
    rcases t2SubsetSpinProd_pm1 idx.1 m.1 with hs | hs <;> simp only [hs]
    · simp only [↓reduceIte, Int.cast_one, Int.cast_neg, one_mul, neg_div]
      exact ⟨by linarith [hA.2], by linarith [hA.1]⟩
    · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one,
        neg_one_mul, neg_neg]
      exact hA
  have hlen : t2AIvlList127.length = 127 := t2AIvlListAux_length 0 127
  have hwh := t2WhSumAux_eq_sum idx.1 0 t2AIvlList127
  have hwh1 : (t2WhSumAux idx.1 0 t2AIvlList127).1 =
      ∑ m : Fin 127, if t2SubsetSpinProd idx.1 m.1 = 1 then -t2AHi m.1 else t2ALo m.1 := by
    rw [hwh.1, hlen, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ if t2SubsetSpinProd idx.1 (0 + j) = 1 then
        -t2AIvlList127[j]!.2 else t2AIvlList127[j]!.1) 127]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [zero_add, t2AIvlList127_getElem m]
  have hwh2 : (t2WhSumAux idx.1 0 t2AIvlList127).2 =
      ∑ m : Fin 127, if t2SubsetSpinProd idx.1 m.1 = 1 then -t2ALo m.1 else t2AHi m.1 := by
    rw [hwh.2, hlen, ← Fin.sum_univ_eq_sum_range
      (fun j ↦ if t2SubsetSpinProd idx.1 (0 + j) = 1 then
        -t2AIvlList127[j]!.1 else t2AIvlList127[j]!.2) 127]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [zero_add, t2AIvlList127_getElem m]
  have hsum_lo : ((t2WhSumAux idx.1 0 t2AIvlList127).1 : ℝ) / 10 ^ 14 ≤
      ∑ m : Fin 127, -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) := by
    rw [hwh1, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (hterm m).1
  have hsum_hi : (∑ m : Fin 127, -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩))) ≤
      ((t2WhSumAux idx.1 0 t2AIvlList127).2 : ℝ) / 10 ^ 14 := by
    rw [hwh2, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (hterm m).2
  rw [t2DerivedCoupling_eq_fin127_sum L hL0 hL1 hL2 S, t2KTable_eq_arr]
  have hneg_sum : -(∑ m : Fin 127,
      isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) /
        (2 : ℝ) ^ 7 =
      (∑ m : Fin 127, -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩))) / 128 := by
    rw [Finset.sum_neg_distrib]; norm_num
  rw [hneg_sum]
  have hlo : ((t2WhSumAux idx.1 0 t2AIvlList127).1 : ℝ) / (128 * 10 ^ 14) ≤
      (∑ m : Fin 127, -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩))) / 128 := by
    rw [mul_comm (128 : ℝ) ((10 : ℝ) ^ 14), ← div_div]
    exact div_le_div_of_nonneg_right hsum_lo (by norm_num)
  have hhi : (∑ m : Fin 127, -(isingSpinProd S.1 (table2FinToSpin7 ⟨m.1, by omega⟩) *
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩))) / 128 ≤
      ((t2WhSumAux idx.1 0 t2AIvlList127).2 : ℝ) / (128 * 10 ^ 14) := by
    rw [mul_comm (128 : ℝ) ((10 : ℝ) ^ 14), ← div_div]
    exact div_le_div_of_nonneg_right hsum_hi (by norm_num)
  have h1R : (-12800 : ℝ) ≤
      ((t2WhSumAux idx.1 0 t2AIvlList127).1 : ℝ) - 12800 * (t2KTabArr[idx.1]! : ℝ) := by
    exact_mod_cast (show (-12800 : ℤ) ≤ _ by omega)
  have h2R : ((t2WhSumAux idx.1 0 t2AIvlList127).2 : ℝ) -
      12800 * (t2KTabArr[idx.1]! : ℝ) ≤ 12800 := by
    exact_mod_cast (show _ ≤ (12800 : ℤ) by omega)
  rw [abs_le]
  constructor <;> linarith

end Table2StageB

/-! ### 5. Stage C: $\lambda_{\max}$ and free-energy enclosures and limits
(``) -/

section Table2StageC

private def t2SumAIvl127 : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps =>
    let r := t2SumAIvl127 ps
    (p.1 + r.1, p.2 + r.2)

private lemma t2SumAIvl127_eq_sum (l : List (ℤ × ℤ)) :
    (t2SumAIvl127 l).1 = (∑ j ∈ Finset.range l.length, l[j]!.1) ∧
      (t2SumAIvl127 l).2 = (∑ j ∈ Finset.range l.length, l[j]!.2) := by
  induction l with
  | nil => simp [t2SumAIvl127]
  | cons p ps ih =>
    rw [t2SumAIvl127, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (p :: ps)[0]! = p := rfl
    have htail1 : ∑ j ∈ Finset.range ps.length, (p :: ps)[j + 1]!.1 =
        ∑ j ∈ Finset.range ps.length, ps[j]!.1 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have htail2 : ∑ j ∈ Finset.range ps.length, (p :: ps)[j + 1]!.2 =
        ∑ j ∈ Finset.range ps.length, ps[j]!.2 :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [h0, htail1, htail2, ← ih.1, ← ih.2]
    exact ⟨add_comm _ _, add_comm _ _⟩

private lemma t2Sum_isingSpinProd_nonempty_of_ne (σ : Fin 7 → Bool) (hσ : σ ≠ fun _ ↦ true) :
    ∑ S : NonemptySubset 7, isingSpinProd S.1 σ = -1 := by
  have hfull : ∑ S : Finset (Fin 7), isingSpinProd S σ =
      ∏ i : Fin 7, (isingSpin (σ i) + 1) := by
    have h := (Fintype.prod_add (fun i : Fin 7 ↦ isingSpin (σ i)) (fun _ : Fin 7 ↦ (1 : ℝ))).symm
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans h
    rw [isingSpinProd_def, Finset.prod_const_one, mul_one]
  have hk : ∃ k : Fin 7, σ k = false := by
    by_contra hc
    push Not at hc
    exact hσ (funext fun i ↦ Bool.eq_true_of_not_eq_false (hc i))
  obtain ⟨k, hk⟩ := hk
  have hprod0 : ∏ i : Fin 7, (isingSpin (σ i) + 1) = 0 :=
    Finset.prod_eq_zero (mem_univ k) (by simp [hk])
  have hsp : ∑ S : Finset (Fin 7), isingSpinProd S σ =
      (∑ S : NonemptySubset 7, isingSpinProd S.1 σ) +
        ∑ S : { S : Finset (Fin 7) // ¬S.Nonempty }, isingSpinProd S.1 σ :=
    (Fintype.sum_subtype_add_sum_subtype (fun S : Finset (Fin 7) ↦ S.Nonempty)
      (fun S ↦ isingSpinProd S σ)).symm
  have hempty : ∑ S : { S : Finset (Fin 7) // ¬S.Nonempty }, isingSpinProd S.1 σ = 1 := by
    have huniq : (Finset.univ : Finset { S : Finset (Fin 7) // ¬S.Nonempty }) =
        {⟨∅, by simp⟩} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff,
        Finset.not_nonempty_iff_eq_empty.mp S.2]
    rw [huniq, Finset.sum_singleton, isingSpinProd_empty]
  linarith

private lemma t2LogLam_eq_check :
    (t2SumAIvl127 t2AIvlList127).1 + 128 * t2LogSLoArr[127]! = 46591230519712024 ∧
      (t2SumAIvl127 t2AIvlList127).2 + 128 * t2LogSHiArr[127]! = 46591230519713012 := by
  decide +kernel

private lemma t2Lam_exp_lo_dec :
    3808954687879 * 1000000000 ≤ (expIvlQ 46591230519712024 12800000000000000).1 := by
  decide

private lemma t2Lam_exp_hi_dec :
    (expIvlQ 46591230519713012 12800000000000000).2 ≤ 3808954687881 * 1000000000 := by
  decide

/-- Perron eigenvalue $\lambda_{\max} \approx 38.0895468788$ and free energy
$-f / (k_B T) = \ln \lambda_{\max} \approx 3.639939884353$ (``). -/
theorem table2_lambdaMax_and_freeEnergy (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights
    let lam := disorderLambdaMax ω prof table2KFree
    |lam - (38.0895468788 : ℝ)| < 1 / 10 ^ 10 ∧
      |Real.log lam - (3.639939884353 : ℝ)| < 1 / 10 ^ 10 := by
  intro ω prof lam
  have hlam_pos : 0 < lam := by
    dsimp only [lam, prof]
    rw [table2Profile_eq]
    exact disorderLambdaMax_pos ω
      (fun τ ↦ by rw [cube3DProfile_apply]; exact table2Weights_pos _) table2KFree
  have hw0 : table2Weights 0 = 1 := by
    simp only [table2Weights_apply, cube3DEvenWeights_def, table2HalfWeights_apply]; norm_num
  let S127 : ℝ := ∑ σ7 : Bool,
    Real.exp (freeBoundaryEnergy table2KFree (fun _ ↦ true) σ7) *
      table2Weights (cube3DBitIdx true true true σ7)
  have hS127_pos : 0 < S127 :=
    Finset.sum_pos (fun _ _ ↦ mul_pos (Real.exp_pos _) (table2Weights_pos _)) Finset.univ_nonempty
  have hlam_eq : lam =
      Real.exp (∑ S : NonemptySubset 7,
        -(∑ σ : NonAllTrueBool 7,
            isingSpinProd S.1 σ.1 * cube3DRhsVec table2Weights table2KFree σ.1) /
          (2 : ℝ) ^ 7) * S127 := by
    dsimp only [lam, ω, prof]
    rw [table2Profile_eq, cube3D_disorderLambdaMax_eq, hw0, div_one]
  have hsum_k :
      (∑ S : NonemptySubset 7,
        -(∑ σ : NonAllTrueBool 7,
            isingSpinProd S.1 σ.1 * cube3DRhsVec table2Weights table2KFree σ.1) /
          (2 : ℝ) ^ 7) =
      (∑ m : Fin 127,
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) / 128 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_comm]
    have hinner :
        (∑ σ : NonAllTrueBool 7, ∑ S : NonemptySubset 7,
          isingSpinProd S.1 σ.1 * cube3DRhsVec table2Weights table2KFree σ.1) =
        -(∑ σ : NonAllTrueBool 7, cube3DRhsVec table2Weights table2KFree σ.1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Finset.sum_mul, t2Sum_isingSpinProd_nonempty_of_ne σ.1 σ.2]; ring
    rw [hinner, neg_neg]
    have hfull :
        (∑ σ : NonAllTrueBool 7, cube3DRhsVec table2Weights table2KFree σ.1) =
        ∑ σ : Fin 7 → Bool, cube3DRhsVec table2Weights table2KFree σ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin 7 → Bool ↦ σ ≠ fun _ ↦ true)
        (fun σ ↦ cube3DRhsVec table2Weights table2KFree σ)]
      have hzero :
          ∑ σ : { σ : Fin 7 → Bool // ¬(σ ≠ fun _ ↦ true) },
            cube3DRhsVec table2Weights table2KFree σ.1 = 0 :=
        Finset.sum_eq_zero fun σ _ ↦ by
          rw [not_not.mp σ.2,
            ← cube3D_rhsVec_eq L hL0 hL1 hL2 table2Weights table2KFree (fun _ ↦ true),
            rhsVec_all_true]
      rw [hzero, add_zero]
    rw [hfull, ← Fintype.sum_bijective table2FinToSpin7 t2FinToSpin7_bijective
      (fun m : Fin 128 ↦ cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 m))
      (fun σ : Fin 7 → Bool ↦ cube3DRhsVec table2Weights table2KFree σ) (fun _ ↦ rfl),
      Fin.sum_univ_castSucc]
    have h127 : cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 (Fin.last 127)) = 0 := by
      have hlast : Fin.last 127 = (⟨127, by decide⟩ : Fin 128) := rfl
      rw [hlast, table2FinToSpin7_127,
        ← cube3D_rhsVec_eq L hL0 hL1 hL2 table2Weights table2KFree (fun _ ↦ true),
        rhsVec_all_true]
    rw [h127, add_zero]
    norm_num
    exact Finset.sum_congr rfl fun m _ ↦ rfl
  have hlog_lam : Real.log lam =
      (∑ m : Fin 127,
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) / 128 +
        Real.log S127 := by
    rw [hlam_eq, hsum_k, Real.log_mul (Real.exp_pos _).ne' hS127_pos.ne', Real.log_exp]
  have hlen : t2AIvlList127.length = 127 := t2AIvlListAux_length 0 127
  have hsum_lo : ((t2SumAIvl127 t2AIvlList127).1 : ℝ) / 10 ^ 14 ≤
      ∑ m : Fin 127,
        cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩) := by
    have hs := (t2SumAIvl127_eq_sum t2AIvlList127).1
    have hs_eq : (t2SumAIvl127 t2AIvlList127).1 = ∑ m : Fin 127, t2ALo m.1 := by
      rw [hs, hlen, ← Fin.sum_univ_eq_sum_range (fun j ↦ t2AIvlList127[j]!.1) 127]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [t2AIvlList127_getElem m]
    rw [hs_eq]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (table2_rhsVec_bounds ⟨m.1, by omega⟩).1
  have hsum_hi :
      (∑ m : Fin 127,
          cube3DRhsVec table2Weights table2KFree (table2FinToSpin7 ⟨m.1, by omega⟩)) ≤
      ((t2SumAIvl127 t2AIvlList127).2 : ℝ) / 10 ^ 14 := by
    have hs := (t2SumAIvl127_eq_sum t2AIvlList127).2
    have hs_eq : (t2SumAIvl127 t2AIvlList127).2 = ∑ m : Fin 127, t2AHi m.1 := by
      rw [hs, hlen, ← Fin.sum_univ_eq_sum_range (fun j ↦ t2AIvlList127[j]!.2) 127]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [t2AIvlList127_getElem m]
    rw [hs_eq]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_le_sum fun m _ ↦ (table2_rhsVec_bounds ⟨m.1, by omega⟩).2
  have hs127 := t2LogS_bounds ⟨127, by decide⟩
  rw [table2FinToSpin7_127] at hs127
  change (t2LogSLoArr[127]! : ℝ) / 10 ^ 14 ≤ Real.log S127 ∧
    Real.log S127 ≤ (t2LogSHiArr[127]! : ℝ) / 10 ^ 14 at hs127
  have hll_lo : (46591230519712024 : ℝ) / 12800000000000000 ≤ Real.log lam := by
    have h1 := div_le_div_of_nonneg_right hsum_lo (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div] at h1
    norm_num at h1 hs127
    have hs : (46591230519712024 : ℝ) / (12800000000000000 : ℝ) =
        ((t2SumAIvl127 t2AIvlList127).1 : ℝ) / (12800000000000000 : ℝ) +
          (t2LogSLoArr[127]! : ℝ) / (100000000000000 : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) t2LogLam_eq_check.1.symm
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h
      rw [h]; ring
    rw [hlog_lam, hs]
    exact add_le_add h1 hs127.1
  have hll_hi : Real.log lam ≤ (46591230519713012 : ℝ) / 12800000000000000 := by
    have h2 := div_le_div_of_nonneg_right hsum_hi (by norm_num : (0 : ℝ) ≤ 128)
    rw [div_div] at h2
    norm_num at h2 hs127
    have hs : (46591230519713012 : ℝ) / (12800000000000000 : ℝ) =
        ((t2SumAIvl127 t2AIvlList127).2 : ℝ) / (12800000000000000 : ℝ) +
          (t2LogSHiArr[127]! : ℝ) / (100000000000000 : ℝ) := by
      have h := congrArg (Int.cast (R := ℝ)) t2LogLam_eq_check.2.symm
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h
      rw [h]; ring
    rw [hlog_lam, hs]
    exact add_le_add h2 hs127.2
  have hlog_bnd : |Real.log lam - (3.639939884353 : ℝ)| < 1 / 10 ^ 10 := by
    rw [abs_lt]; constructor <;> linarith
  have hexp_lo := (expIvlQ_sound 46591230519712024 12800000000000000 (by decide)).1
  have hexp_hi := (expIvlQ_sound 46591230519713012 12800000000000000 (by decide)).2
  have hlam_lo : ((expIvlQ 46591230519712024 12800000000000000).1 : ℝ) / expScaleD ≤ lam := by
    refine hexp_lo.trans ((Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hlam_pos))
    push_cast; exact hll_lo
  have hlam_hi : lam ≤ ((expIvlQ 46591230519713012 12800000000000000).2 : ℝ) / expScaleD := by
    refine (Real.exp_log hlam_pos).symm.trans_le ((Real.exp_le_exp.mpr ?_).trans hexp_hi)
    push_cast; exact hll_hi
  have hE : (0 : ℝ) < expScaleD := expScaleD_pos
  have hnum_lo : (38.08954687879 : ℝ) ≤
      ((expIvlQ 46591230519712024 12800000000000000).1 : ℝ) / expScaleD := by
    rw [le_div_iff₀ hE, expScaleD_def]
    have hcast : ((3808954687879 * 1000000000 : ℕ) : ℝ) ≤
        ((expIvlQ 46591230519712024 12800000000000000).1 : ℝ) := by
      exact_mod_cast t2Lam_exp_lo_dec
    push_cast at hcast ⊢; linarith
  have hnum_hi : ((expIvlQ 46591230519713012 12800000000000000).2 : ℝ) / expScaleD ≤
      (38.08954687881 : ℝ) := by
    rw [div_le_iff₀ hE, expScaleD_def]
    have hcast : ((expIvlQ 46591230519713012 12800000000000000).2 : ℝ) ≤
        ((3808954687881 * 1000000000 : ℕ) : ℝ) := by
      exact_mod_cast t2Lam_exp_hi_dec
    push_cast at hcast ⊢; linarith
  have hlam_bnd : |lam - (38.0895468788 : ℝ)| < 1 / 10 ^ 10 := by
    rw [abs_lt]; constructor <;> linarith
  exact ⟨hlam_bnd, hlog_bnd⟩

/-- Right eigenvector theorem for the Table 2 disorder solution. -/
theorem table2_eigenvector_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights
    let V := liftedEigenvector ω prof
    let K := combinedCoupling table2KFree (disorderDerivedCoupling ω prof table2KFree)
    transferMatrix ω K *ᵥ V = disorderLambdaMax ω prof table2KFree • V := by
  intro ω prof V K
  dsimp only [V, K, prof, ω]
  rw [table2Profile_eq]
  exact cube3D_disorder_eigenvector L hL0 hL1 hL2 table2Weights_pos table2KFree

/-- Perron root theorem for the Table 2 disorder solution. -/
theorem table2_perronRoot_eq (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1) (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights
    let K := combinedCoupling table2KFree (disorderDerivedCoupling ω prof table2KFree)
    (transferMatrix ω K).perronRoot = disorderLambdaMax ω prof table2KFree := by
  intro ω prof K
  dsimp only [K, prof, ω]
  rw [table2Profile_eq]
  exact cube3D_perronRoot L hL0 hL1 hL2 table2Weights_pos table2KFree

/-- Fixed-cross-section thermodynamic-limit free energy for Table 2 (``). -/
theorem table2_tendsto_freeEnergy (L : Fin 3 → ℕ) (hL0 : 3 ≤ L 0) (hL1 : 2 ≤ L 1)
    (hL2 : 2 ≤ L 2) :
    let ω := cube3DSupport L hL0 hL1 hL2
    let prof := cube3DEvenProfile L hL0 hL1 hL2 table2HalfWeights
    let K := combinedCoupling table2KFree (disorderDerivedCoupling ω prof table2KFree)
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else @helicalPartition L_tot ⟨h0⟩ 7 ω K))
      atTop (𝓝 (Real.log (disorderLambdaMax ω prof table2KFree))) := by
  intro ω prof K
  dsimp only [K, prof, ω]
  rw [table2Profile_eq]
  exact cube3D_tendsto_freeEnergy L hL0 hL1 hL2 table2Weights_pos table2KFree

/-- True 3D growing-lattice thermodynamic-limit free energy for Table 2
(``). -/
theorem table2_tendsto_freeEnergy_growingLattice (L : ℕ → Fin 3 → ℕ)
    (hL0 : ∀ n, 3 ≤ L n 0) (hL1 : ∀ n, 2 ≤ L n 1) (hL2 : ∀ n, 2 ≤ L n 2)
    (hL2_inf : Tendsto (fun n ↦ (L n 2 : ℝ)) atTop atTop) :
    let L_std : Fin 3 → ℕ := ![3, 2, 2]
    let ω_std := cube3DSupport L_std (by decide) (by decide) (by decide)
    let prof_std := cube3DEvenProfile L_std (by decide) (by decide) (by decide)
      table2HalfWeights
    Tendsto (fun n ↦
        let ω_n := cube3DSupport (L n) (hL0 n) (hL1 n) (hL2 n)
        let prof_n := cube3DEvenProfile (L n) (hL0 n) (hL1 n) (hL2 n) table2HalfWeights
        let K_n := combinedCoupling table2KFree (disorderDerivedCoupling ω_n prof_n table2KFree)
        let _ : NeZero (latticeSize (L n)) := ⟨(latticeSize_pos fun i ↦ by
          fin_cases i <;> dsimp <;>
            (have := hL0 n; have := hL1 n; have := hL2 n; omega)).ne'⟩
        (latticeSize (L n) : ℝ)⁻¹ * Real.log (helicalPartition (latticeSize (L n)) ω_n K_n))
      atTop (𝓝 (Real.log (disorderLambdaMax ω_std prof_std table2KFree))) := by
  intro L_std ω_std prof_std
  dsimp only [prof_std]
  simp only [table2Profile_eq]
  exact cube3D_tendsto_freeEnergy_growingLattice L hL0 hL1 hL2 hL2_inf
    table2Weights_pos table2KFree

end Table2StageC

end Papers.arxiv_2103_08425

end
