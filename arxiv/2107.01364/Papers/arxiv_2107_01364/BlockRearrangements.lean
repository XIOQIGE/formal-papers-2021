module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Gilula,
   "A Class of Simple Rearrangements of the Alternating Harmonic Series", arXiv:2107.01364 (v1),
   https://arxiv.org/abs/2107.01364, Amer. Math. Monthly 125 (2018), no. 3, 245-256,
   doi:10.1080/00029890.2017.1409571. Original paper copyright (c) 2018 Maxim Gilula, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2107_01364.Density
public import Papers.arxiv_2107_01364.Permutations

import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication

/-!
# Order-`m` Cyclic and Modular Block Rearrangements of the Alternating Harmonic Series

Formalizes the order-`m` cyclic residue-class rearrangement formula, the modular `pᵢ`-block
permutation `modBlockPerm` and its limit formula, Knopp's `(p₁, p₂)` specialization, and both
the digamma and direct Euler–Mascheroni proofs of convergence to `0` for the `(1, 4)` rearrangement
from Maxim Gilula, *A Class of Simple Rearrangements of the Alternating Harmonic Series*
(`arXiv:2107.01364v1`).

## Main declarations

- `Papers.arxiv_2107_01364.tendsto_sum_range_cyclicResiduePerm`,
  `Papers.arxiv_2107_01364.tendsto_cyclicResiduePerm`: order-`m` cyclic residue-class rearrangement
  limit formula (`arXiv:2107.01364v1`, Section 2.4, Corollary 2).
- `Papers.arxiv_2107_01364.cyclicResiduePerm_six_ten_fifteen_order`,
  `Papers.arxiv_2107_01364.tendsto_cyclicResiduePerm_six_ten_fifteen`: order-`3` witness on
  `a = ![6, 10, 15]`, `b = ![1, 2, 3]`.
- `Papers.arxiv_2107_01364.modBlockPeriod`, `Papers.arxiv_2107_01364.modBlockPerm`,
  `Papers.arxiv_2107_01364.modBlockPerm_block_apply`,
  `Papers.arxiv_2107_01364.modBlockRearrangementValue`,
  `Papers.arxiv_2107_01364.modBlockRearrangementValue_eq_sum`,
  `Papers.arxiv_2107_01364.tendsto_sum_range_modBlockPerm`,
  `tendsto_modBlockPerm`: explicit bijection on `ℕ+` taking `p i` consecutive
  terms congruent to `i + 1` modulo `2 * N` (`0 ≤ i < 2 * N`) and its limit value.
- `Papers.arxiv_2107_01364.knoppPerm`, `Papers.arxiv_2107_01364.modBlockRearrangementValue_two`,
  `tendsto_knoppPerm`, `knoppPerm_one_four_block_terms`,
  `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four`,
  `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four_direct`: Knopp's `(p₁, p₂)` specialization and
  the `(1, 4)` rearrangement converging to `0` via digamma and directly via Euler–Mascheroni.

## Source correspondence

- Section 2.2(C) (`main.tex`, lines 223–235):
  `Papers.arxiv_2107_01364.knoppPerm_one_four_block_terms`,
  `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four_direct`.
- Section 2.2(D) (`main.tex`, lines 75, 236–251):
  `Papers.arxiv_2107_01364.modBlockPeriod`, `Papers.arxiv_2107_01364.modBlockPerm`,
  `modBlockRearrangementValue`, `tendsto_modBlockPerm`,
  `Papers.arxiv_2107_01364.knoppPerm`, `Papers.arxiv_2107_01364.tendsto_knoppPerm`,
  `Papers.arxiv_2107_01364.tendsto_knoppPerm_one_four`.
- Section 2.4, Corollary 2 (`main.tex`, lines 328–347):
  `Papers.arxiv_2107_01364.tendsto_sum_range_cyclicResiduePerm`,
  `Papers.arxiv_2107_01364.tendsto_cyclicResiduePerm`,
  `Papers.arxiv_2107_01364.cyclicResiduePerm_six_ten_fifteen_order`,
  `Papers.arxiv_2107_01364.tendsto_cyclicResiduePerm_six_ten_fifteen`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01364

open Filter Topology

private lemma tendsto_perm_coe_atTop (φ : Equiv.Perm ℕ+) :
    Tendsto (fun n : ℕ ↦ (φ n.succPNat : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let K : ℕ := (Finset.Icc 1 M).sup (fun k ↦ (φ.symm k.toPNat' : ℕ))
  refine ⟨K, fun n hn ↦ ?_⟩
  have hlt : M < (φ n.succPNat : ℕ) := by
    by_contra hle
    rw [not_lt] at hle
    have hmem : (φ n.succPNat : ℕ) ∈ Finset.Icc 1 M :=
      Finset.mem_Icc.mpr ⟨(φ n.succPNat).pos, hle⟩
    have hsup : (φ.symm ((φ n.succPNat : ℕ)).toPNat' : ℕ) ≤ K :=
      Finset.le_sup (f := fun k ↦ (φ.symm k.toPNat' : ℕ)) hmem
    have hto : ((φ n.succPNat : ℕ)).toPNat' = φ n.succPNat := PNat.eq (by simp)
    rw [hto, Equiv.symm_apply_apply, Nat.succPNat_coe] at hsup
    omega
  exact le_trans hM.le (Nat.cast_le.mpr hlt.le)

private lemma tendsto_perm_altHarmonic (φ : Equiv.Perm ℕ+) :
    Tendsto (fun n : ℕ ↦
      (-1 : ℝ) ^ ((φ n.succPNat : ℕ) + 1) / (φ n.succPNat : ℝ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm :
      (fun n : ℕ ↦ ‖(-1 : ℝ) ^ ((φ n.succPNat : ℕ) + 1) / (φ n.succPNat : ℝ)‖) =
        fun n : ℕ ↦ (φ n.succPNat : ℝ)⁻¹ := by
    ext n
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs,
      abs_of_pos (Nat.cast_pos.mpr (φ n.succPNat).pos), one_div]
  rw [hnorm]
  exact tendsto_inv_atTop_zero.comp (tendsto_perm_coe_atTop φ)

private lemma tendsto_sum_Icc_one_of_sum_range {φ : Equiv.Perm ℕ+} {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ ((φ n.succPNat : ℕ) + 1) / (φ n.succPNat : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ ((φ n.toPNat' : ℕ) + 1) / (φ n.toPNat' : ℝ)) atTop (𝓝 L) := by
  rw [Filter.tendsto_sum_Icc_one_iff_tendsto_sum_range]
  refine h.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hpn : (n + 1).toPNat' = n.succPNat := PNat.eq (by simp)
  rw [hpn]

private lemma sum_range_two_mul_neg_one_pow (M a b : ℕ) :
    ∑ t ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a * t + b) =
      (M : ℝ) * ((-1 : ℝ) ^ b + (-1 : ℝ) ^ (a + b)) := by
  rw [mul_comm 2 M, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
  have hpair : ∀ k : ℕ,
      ∑ r ∈ Finset.range 2, (-1 : ℝ) ^ (a * (2 * k + r) + b) =
        (-1 : ℝ) ^ b + (-1 : ℝ) ^ (a + b) := by
    intro k
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (-1 : ℝ) ^ (a * (2 * k + 0) + b) = (-1 : ℝ) ^ b := by
      rw [add_zero, show a * (2 * k) + b = 2 * (a * k) + b by ring, pow_add, pow_mul]
      norm_num
    have h1 : (-1 : ℝ) ^ (a * (2 * k + 1) + b) = (-1 : ℝ) ^ (a + b) := by
      rw [show a * (2 * k + 1) + b = 2 * (a * k) + (a + b) by ring, pow_add, pow_mul]
      norm_num
    rw [h0, h1]
  simp_rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_fin_two_mul_alternating_digamma {M a b : ℕ} (hM : 0 < M) (ha : 0 < a)
    (hb : 0 < b) :
    ∑ t : Fin (2 * M),
        ((-1 : ℝ) ^ (a * t.val + b + 1) / (2 * (a : ℝ) * (M : ℝ))) *
          Real.digamma (((a : ℝ) * (t.val : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (M : ℝ))) =
      ((-1 : ℝ) ^ (b + 1) / (2 * (a : ℝ))) *
        (Real.digamma (((b : ℝ) / a) / 2) +
          (-1 : ℝ) ^ a * Real.digamma (((b : ℝ) / a + 1) / 2) -
          (1 + (-1 : ℝ) ^ a) * Real.log M) := by
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
    ((-1 : ℝ) ^ (a * t + b + 1) / (2 * (a : ℝ) * (M : ℝ))) *
      Real.digamma (((a : ℝ) * (t : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (M : ℝ))))]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ t : ℕ,
      ((-1 : ℝ) ^ (a * t + b + 1) / (2 * (a : ℝ) * (M : ℝ))) *
          Real.digamma (((a : ℝ) * (t : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (M : ℝ))) =
        ((-1 : ℝ) ^ (b + 1) / (2 * (a : ℝ) * (M : ℝ))) *
          ((-1 : ℝ) ^ (t * a) *
            Real.digamma (((t : ℝ) + (b : ℝ) / a) / (2 * (M : ℝ)))) := by
    intro t
    have hpow : (-1 : ℝ) ^ (a * t + b + 1) = (-1 : ℝ) ^ (b + 1) * (-1 : ℝ) ^ (t * a) := by
      rw [show a * t + b + 1 = (b + 1) + t * a by ring, pow_add]
    have harg : ((a : ℝ) * (t : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (M : ℝ)) =
        ((t : ℝ) + (b : ℝ) / a) / (2 * (M : ℝ)) := by
      field_simp
    rw [hpow, harg]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hba_pos : (0 : ℝ) < (b : ℝ) / a :=
    div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr ha)
  rw [Real.sum_range_two_mul_alternating_digamma hM a hba_pos]
  field_simp

private lemma cyclic_paired_block_hasSum {m : ℕ} (a b : Fin m → ℕ+) (i : Fin m) :
    HasSum
      (fun k : ℕ ↦
        ∑ t ∈ Finset.range (2 * cyclicBlockQuotient a i),
          (-1 : ℝ) ^
            ((2 * (a (cyclicNextIdx i) : ℕ) * cyclicBlockQuotient a i * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i)) + 1) /
            ((2 * (a (cyclicNextIdx i) : ℕ) * cyclicBlockQuotient a i * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i) : ℕ) : ℝ) -
        ∑ t ∈ Finset.range (2 * cyclicBlockQuotient a (cyclicNextIdx i)),
          (-1 : ℝ) ^
            ((2 * cyclicBlockPeriod a * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i)) + 1) /
            ((2 * cyclicBlockPeriod a * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i) : ℕ) : ℝ))
      ((1 / 2 : ℝ) *
        (Real.log ((a i : ℝ) / a (cyclicNextIdx i)) *
          (((-1 : ℝ) ^ (b (cyclicNextIdx i) : ℕ) +
            (-1 : ℝ) ^ ((a (cyclicNextIdx i) : ℕ) + b (cyclicNextIdx i))) /
            a (cyclicNextIdx i)))) := by
  let j := cyclicNextIdx i
  let Qi := cyclicBlockQuotient a i
  let Qj := cyclicBlockQuotient a j
  let P := cyclicBlockPeriod a
  let ι := Fin (2 * Qi) ⊕ Fin (2 * Qj)
  let α : ι → ℝ := Sum.elim
    (fun _ ↦ 2 * (a j : ℝ) * (Qi : ℝ))
    (fun _ ↦ 2 * (P : ℝ))
  let β : ι → ℝ := Sum.elim
    (fun t ↦ (a j : ℝ) * (t.val : ℝ) + (b j : ℝ))
    (fun t ↦ (a j : ℝ) * (t.val : ℝ) + (b j : ℝ))
  let c : ι → ℝ := Sum.elim
    (fun t ↦ (-1 : ℝ) ^ ((a j : ℕ) * t.val + (b j : ℕ) + 1))
    (fun t ↦ -((-1 : ℝ) ^ ((a j : ℕ) * t.val + (b j : ℕ) + 1)))
  have hQi_pos : 0 < Qi := cyclicBlockQuotient_pos a i
  have hQj_pos : 0 < Qj := cyclicBlockQuotient_pos a j
  have hP_pos : 0 < P := cyclicBlockPeriod_pos a
  have hα_pos : ∀ x : ι, 0 < α x := by
    rintro (t | t)
    · dsimp [α]
      have h1 : (0 : ℝ) < a j := Nat.cast_pos.mpr (a j).pos
      have h2 : (0 : ℝ) < Qi := Nat.cast_pos.mpr hQi_pos
      positivity
    · dsimp [α]
      have h1 : (0 : ℝ) < P := Nat.cast_pos.mpr hP_pos
      positivity
  have hβ_pos : ∀ x : ι, 0 < β x := by
    rintro (t | t) <;>
    · dsimp [β]
      have hb : (0 : ℝ) < b j := Nat.cast_pos.mpr (b j).pos
      positivity
  have hP_eq_j : (P : ℝ) = (a j : ℝ) * (Qj : ℝ) := by
    exact_mod_cast (mul_cyclicBlockQuotient a j).symm
  have hP_eq_i : (P : ℝ) = (a i : ℝ) * (Qi : ℝ) := by
    exact_mod_cast (mul_cyclicBlockQuotient a i).symm
  have hbal : ∑ x : ι, c x / α x = 0 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ t : Fin (2 * Qi), c (Sum.inl t) / α (Sum.inl t) =
        ((-1 : ℝ) ^ ((b j : ℕ) + 1) + (-1 : ℝ) ^ ((a j : ℕ) + ((b j : ℕ) + 1))) /
          (2 * (a j : ℝ)) := by
      dsimp [c, α]
      simp_rw [← Finset.sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ (-1 : ℝ) ^ ((a j : ℕ) * t + (b j : ℕ) + 1))]
      have hsum := sum_range_two_mul_neg_one_pow Qi (a j : ℕ) ((b j : ℕ) + 1)
      have heq : ∑ i ∈ Finset.range (2 * Qi), (-1 : ℝ) ^ ((a j : ℕ) * i + (b j : ℕ) + 1) =
          ∑ t ∈ Finset.range (2 * Qi), (-1 : ℝ) ^ ((a j : ℕ) * t + ((b j : ℕ) + 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [add_assoc]
      rw [heq, hsum]
      have hQi0 : (Qi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQi_pos.ne'
      have haj0 : (a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a j).pos.ne'
      field_simp
    have h2 : ∑ t : Fin (2 * Qj), c (Sum.inr t) / α (Sum.inr t) =
        -(((-1 : ℝ) ^ ((b j : ℕ) + 1) + (-1 : ℝ) ^ ((a j : ℕ) + ((b j : ℕ) + 1))) /
          (2 * (a j : ℝ))) := by
      dsimp [c, α]
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ (-1 : ℝ) ^ ((a j : ℕ) * t + (b j : ℕ) + 1))]
      have heq : ∑ i ∈ Finset.range (2 * Qj), (-1 : ℝ) ^ ((a j : ℕ) * i + (b j : ℕ) + 1) =
          ∑ t ∈ Finset.range (2 * Qj), (-1 : ℝ) ^ ((a j : ℕ) * t + ((b j : ℕ) + 1)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [add_assoc]
      rw [heq, sum_range_two_mul_neg_one_pow, hP_eq_j]
      have hQj0 : (Qj : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQj_pos.ne'
      have haj0 : (a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a j).pos.ne'
      field_simp
    rw [h1, h2, add_neg_cancel]
  have hrat := Real.hasSum_ratBlock_series hα_pos hβ_pos hbal
  have hrewrite :
      (fun k : ℕ ↦ ∑ x : ι, c x / (α x * k + β x)) =
      (fun k : ℕ ↦
        ∑ t ∈ Finset.range (2 * Qi),
          (-1 : ℝ) ^
            ((2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t + b j) + 1) /
            ((2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t + b j : ℕ) : ℝ) -
        ∑ t ∈ Finset.range (2 * Qj),
          (-1 : ℝ) ^
            ((2 * P * k + (a j : ℕ) * t + b j) + 1) /
            ((2 * P * k + (a j : ℕ) * t + b j : ℕ) : ℝ)) := by
    ext k
    rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
        (-1 : ℝ) ^ ((2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t + b j) + 1) /
          ((2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t + b j : ℕ) : ℝ))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [c, α, β]
      have hpow : (-1 : ℝ) ^ ((2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t.val + b j) + 1) =
          (-1 : ℝ) ^ ((a j : ℕ) * t.val + (b j : ℕ) + 1) := by
        rw [show (2 * (a j : ℕ) * Qi * k + (a j : ℕ) * t.val + (b j : ℕ)) + 1 =
            2 * ((a j : ℕ) * Qi * k) + ((a j : ℕ) * t.val + (b j : ℕ) + 1) by ring,
          pow_add, pow_mul]
        norm_num
      rw [hpow]
      push_cast
      ring_nf
    · rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ ↦
        -((-1 : ℝ) ^ ((2 * P * k + (a j : ℕ) * t + b j) + 1) /
          ((2 * P * k + (a j : ℕ) * t + b j : ℕ) : ℝ)))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [c, α, β]
      have hpow : (-1 : ℝ) ^ ((2 * P * k + (a j : ℕ) * t.val + b j) + 1) =
          (-1 : ℝ) ^ ((a j : ℕ) * t.val + (b j : ℕ) + 1) := by
        rw [show (2 * P * k + (a j : ℕ) * t.val + (b j : ℕ)) + 1 =
            2 * (P * k) + ((a j : ℕ) * t.val + (b j : ℕ) + 1) by ring,
          pow_add, pow_mul]
        norm_num
      rw [hpow, neg_div, neg_inj]
      push_cast
      ring_nf
  have hval :
      - ∑ x : ι, (c x / α x) * Real.digamma (β x / α x) =
        (1 / 2 : ℝ) *
          (Real.log ((a i : ℝ) / a j) *
            (((-1 : ℝ) ^ (b j : ℕ) + (-1 : ℝ) ^ ((a j : ℕ) + b j)) / a j)) := by
    have haj0 : (a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a j).pos.ne'
    have hai0 : (a i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a i).pos.ne'
    have hQi0 : (Qi : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQi_pos.ne'
    have hQj0 : (Qj : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQj_pos.ne'
    have hdig1 :
        ∑ t : Fin (2 * Qi), (c (Sum.inl t) / α (Sum.inl t)) *
            Real.digamma (β (Sum.inl t) / α (Sum.inl t)) =
          ((-1 : ℝ) ^ ((b j : ℕ) + 1) / (2 * (a j : ℝ))) *
            (Real.digamma (((b j : ℝ) / a j) / 2) +
              (-1 : ℝ) ^ (a j : ℕ) * Real.digamma (((b j : ℝ) / a j + 1) / 2) -
              (1 + (-1 : ℝ) ^ (a j : ℕ)) * Real.log Qi) := by
      simpa [c, α, β] using sum_fin_two_mul_alternating_digamma hQi_pos (a j).pos (b j).pos
    have hdig2 :
        ∑ t : Fin (2 * Qj), (c (Sum.inr t) / α (Sum.inr t)) *
            Real.digamma (β (Sum.inr t) / α (Sum.inr t)) =
          -(((-1 : ℝ) ^ ((b j : ℕ) + 1) / (2 * (a j : ℝ))) *
            (Real.digamma (((b j : ℝ) / a j) / 2) +
              (-1 : ℝ) ^ (a j : ℕ) * Real.digamma (((b j : ℝ) / a j + 1) / 2) -
              (1 + (-1 : ℝ) ^ (a j : ℕ)) * Real.log Qj)) := by
      have hsub := sum_fin_two_mul_alternating_digamma hQj_pos (a j).pos (b j).pos
      rw [← hsub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [c, α, β]
      rw [hP_eq_j, neg_div, neg_mul, ← mul_assoc]
    rw [Fintype.sum_sum_type, hdig1, hdig2]
    have hlog_ratio : Real.log (Qi : ℝ) - Real.log (Qj : ℝ) = Real.log ((a j : ℝ) / a i) := by
      have hdiv : (Qi : ℝ) / (Qj : ℝ) = (a j : ℝ) / (a i : ℝ) := by
        have heq : (a i : ℝ) * (Qi : ℝ) = (a j : ℝ) * (Qj : ℝ) := by
          rw [← hP_eq_i, ← hP_eq_j]
        field_simp
        linarith
      rw [← Real.log_div hQi0 hQj0, hdiv]
    have hlog_inv : Real.log ((a j : ℝ) / a i) = -Real.log ((a i : ℝ) / a j) := by
      rw [← Real.log_inv, inv_div]
    have hpow_neg : (-1 : ℝ) ^ ((b j : ℕ) + 1) * (1 + (-1 : ℝ) ^ (a j : ℕ)) =
        -((-1 : ℝ) ^ (b j : ℕ) + (-1 : ℝ) ^ ((a j : ℕ) + b j)) := by
      rw [pow_succ, pow_add]
      ring
    calc
      -(((((-1 : ℝ) ^ ((b j : ℕ) + 1) / (2 * (a j : ℝ))) *
            (Real.digamma (((b j : ℝ) / a j) / 2) +
              (-1 : ℝ) ^ (a j : ℕ) * Real.digamma (((b j : ℝ) / a j + 1) / 2) -
              (1 + (-1 : ℝ) ^ (a j : ℕ)) * Real.log Qi)) +
          -(((-1 : ℝ) ^ ((b j : ℕ) + 1) / (2 * (a j : ℝ))) *
            (Real.digamma (((b j : ℝ) / a j) / 2) +
              (-1 : ℝ) ^ (a j : ℕ) * Real.digamma (((b j : ℝ) / a j + 1) / 2) -
              (1 + (-1 : ℝ) ^ (a j : ℕ)) * Real.log Qj)))) =
          (((-1 : ℝ) ^ ((b j : ℕ) + 1) * (1 + (-1 : ℝ) ^ (a j : ℕ))) / (2 * (a j : ℝ))) *
            (Real.log (Qi : ℝ) - Real.log (Qj : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (Real.log ((a i : ℝ) / a j) *
            (((-1 : ℝ) ^ (b j : ℕ) + (-1 : ℝ) ^ ((a j : ℕ) + b j)) / a j)) := by
        rw [hlog_ratio, hlog_inv, hpow_neg]
        ring
  rw [hrewrite, hval] at hrat
  exact hrat

/-! ### 1. Order-`m` Cyclic Residue-Class Rearrangements (Section 2.4, Corollary 2) -/

/-- Order-`m` cyclic residue-class rearrangement of the alternating harmonic series (`0`-indexed
partial sums over `Finset.range N`) converges to `cyclicRearrangementValue a b`. -/
theorem tendsto_sum_range_cyclicResiduePerm {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ ((cyclicResiduePerm a b hb hdisj n.succPNat : ℕ) + 1) /
        (cyclicResiduePerm a b hb hdisj n.succPNat : ℝ))
      atTop (𝓝 (cyclicRearrangementValue a b)) := by
  let φ := cyclicResiduePerm a b hb hdisj
  let P := cyclicBlockPeriod a
  have h2P : 0 < 2 * P := Nat.mul_pos (by norm_num) (cyclicBlockPeriod_pos a)
  rw [Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks (tendsto_perm_altHarmonic φ) h2P]
  let f : ℕ+ → ℝ := fun n ↦ (-1 : ℝ) ^ ((n : ℕ) + 1) / (n : ℝ)
  have hAH :
      Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (2 * P),
          f (Nat.succPNat (2 * P * k + j)))
        atTop (𝓝 (Real.log 2)) := by
    have hmul : Tendsto (fun M : ℕ ↦ M * (2 * P)) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_right M h2P) tendsto_id
    have hlim := Real.tendsto_sum_range_alternatingHarmonic.comp hmul
    refine hlim.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    push_cast
    rw [add_assoc (2 * P * k + j) 1 1, pow_add (-1 : ℝ) (2 * P * k + j) (1 + 1)]
    norm_num
  have hcorr :
      Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M, ∑ i : Fin m,
          (∑ t ∈ Finset.range (2 * cyclicBlockQuotient a i),
            f ⟨2 * (a (cyclicNextIdx i) : ℕ) * cyclicBlockQuotient a i * k +
              (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
              Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩ -
          ∑ t ∈ Finset.range (2 * cyclicBlockQuotient a (cyclicNextIdx i)),
            f ⟨2 * P * k + (a (cyclicNextIdx i) : ℕ) * t + b (cyclicNextIdx i),
              Nat.add_pos_right _ (b (cyclicNextIdx i)).pos⟩))
        atTop (𝓝 (∑ i : Fin m, (1 / 2 : ℝ) *
          (Real.log ((a i : ℝ) / a (cyclicNextIdx i)) *
            (((-1 : ℝ) ^ (b (cyclicNextIdx i) : ℕ) +
              (-1 : ℝ) ^ ((a (cyclicNextIdx i) : ℕ) + b (cyclicNextIdx i))) /
              a (cyclicNextIdx i))))) := by
    have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
      (cyclic_paired_block_hasSum a b i).tendsto_sum_nat
    refine hsum.congr fun M ↦ ?_
    rw [Finset.sum_comm]
    dsimp only [f, P]
    rfl
  have hcomb := hAH.add hcorr
  have hval : Real.log 2 + ∑ i : Fin m, (1 / 2 : ℝ) *
      (Real.log ((a i : ℝ) / a (cyclicNextIdx i)) *
        (((-1 : ℝ) ^ (b (cyclicNextIdx i) : ℕ) +
          (-1 : ℝ) ^ ((a (cyclicNextIdx i) : ℕ) + b (cyclicNextIdx i))) /
          a (cyclicNextIdx i))) = cyclicRearrangementValue a b := by
    rw [cyclicRearrangementValue_def, ← Finset.mul_sum]
    congr 2
  rw [hval] at hcomb
  refine hcomb.congr fun M ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (sum_block_cyclicResiduePerm_paired a b hb hdisj f k).symm

/-- Order-`m` cyclic residue-class rearrangement of the alternating harmonic series (`1`-indexed
partial sums over `Finset.Icc 1 N`) converges to `cyclicRearrangementValue a b`. -/
theorem tendsto_cyclicResiduePerm {m : ℕ} (a b : Fin m → ℕ+) (hb : ∀ i, b i < a i)
    (hdisj : ∀ i j, i ≠ j → ¬ ((Nat.gcd (a i) (a j) : ℤ) ∣ (b i : ℤ) - b j)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ ((cyclicResiduePerm a b hb hdisj n.toPNat' : ℕ) + 1) /
        (cyclicResiduePerm a b hb hdisj n.toPNat' : ℝ))
      atTop (𝓝 (cyclicRearrangementValue a b)) :=
  tendsto_sum_Icc_one_of_sum_range (tendsto_sum_range_cyclicResiduePerm a b hb hdisj)

/-- Concrete order-`3` witness: `cyclicResiduePerm ![6, 10, 15] ![1, 2, 3]` has order `3`. -/
theorem cyclicResiduePerm_six_ten_fifteen_order :
    orderOf (cyclicResiduePerm (![6, 10, 15] : Fin 3 → ℕ+) (![1, 2, 3] : Fin 3 → ℕ+)
      (by decide) (by decide)) = 3 :=
  orderOf_cyclicResiduePerm (by norm_num : 0 < 3) ![6, 10, 15] ![1, 2, 3] (by decide) (by decide)

/-- Concrete order-`3` witness: the alternating harmonic series rearranged by
`cyclicResiduePerm ![6, 10, 15] ![1, 2, 3]` converges to
`cyclicRearrangementValue ![6, 10, 15] ![1, 2, 3]`. -/
theorem tendsto_cyclicResiduePerm_six_ten_fifteen :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ ((cyclicResiduePerm (![6, 10, 15] : Fin 3 → ℕ+) (![1, 2, 3] : Fin 3 → ℕ+)
        (by decide) (by decide) n.toPNat' : ℕ) + 1) /
        (cyclicResiduePerm (![6, 10, 15] : Fin 3 → ℕ+) (![1, 2, 3] : Fin 3 → ℕ+)
          (by decide) (by decide) n.toPNat' : ℝ))
      atTop (𝓝 (cyclicRearrangementValue ![6, 10, 15] ![1, 2, 3])) :=
  tendsto_cyclicResiduePerm ![6, 10, 15] ![1, 2, 3] (by decide) (by decide)

/-! ### 2. Modular `pᵢ`-Block Permutation and Convergence (Section 2.2(D)) -/

/-- Block period `∑ i : Fin (2 * N), (p i : ℕ)` for `modBlockPerm`. -/
def modBlockPeriod {N : ℕ} (p : Fin (2 * N) → ℕ+) : ℕ :=
  ∑ i : Fin (2 * N), (p i : ℕ)

/-- Defining equation for `modBlockPeriod`. -/
theorem modBlockPeriod_def {N : ℕ} (p : Fin (2 * N) → ℕ+) :
    modBlockPeriod p = ∑ i : Fin (2 * N), (p i : ℕ) :=
  rfl

/-- Positivity of `modBlockPeriod p` when `0 < N`. -/
theorem modBlockPeriod_pos {N : ℕ} (hN : 0 < N) (p : Fin (2 * N) → ℕ+) :
    0 < modBlockPeriod p := by
  rw [modBlockPeriod_def]
  have h2N : 0 < 2 * N := Nat.mul_pos (by norm_num) hN
  let i0 : Fin (2 * N) := ⟨0, h2N⟩
  exact lt_of_lt_of_le (p i0).pos
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (p i : ℕ)) (Finset.mem_univ i0))

/-- Explicit computable bijection on `ℕ+` selecting `p i` consecutive unused positive integers
congruent to `i.val + 1` modulo `2 * N` (`i : Fin (2 * N)`), and repeating cyclically. -/
def modBlockPerm {N : ℕ} (hN : 0 < N) (p : Fin (2 * N) → ℕ+) : Equiv.Perm ℕ+ :=
  let P := modBlockPeriod p
  let hP : 0 < P := modBlockPeriod_pos hN p
  let h2N : 0 < 2 * N := Nat.mul_pos (by norm_num) hN
  let e1 : ℕ+ ≃ ℕ :=
    { toFun := PNat.natPred
      invFun := Nat.succPNat
      left_inv := PNat.succPNat_natPred
      right_inv := fun k ↦ by simp [PNat.natPred] }
  let e2 : ℕ ≃ ℕ × Fin P :=
    { toFun := fun k ↦ (k / P, ⟨k % P, Nat.mod_lt k hP⟩)
      invFun := fun qr ↦ P * qr.1 + qr.2.val
      left_inv := fun k ↦ Nat.div_add_mod k P
      right_inv := fun qr ↦ by
        rcases qr with ⟨q, r⟩
        apply Prod.ext
        · dsimp
          rw [Nat.mul_add_div hP, Nat.div_eq_of_lt r.isLt, add_zero]
        · apply Fin.ext
          dsimp
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
  let e3 : ℕ × Fin P ≃ ℕ × ((i : Fin (2 * N)) × Fin (p i : ℕ)) :=
    Equiv.prodCongr (Equiv.refl ℕ)
      (finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm
  let e4 : (ℕ × ((i : Fin (2 * N)) × Fin (p i : ℕ))) ≃ ℕ+ :=
    { toFun := fun x ↦ ⟨2 * N * ((p x.2.1 : ℕ) * x.1 + x.2.2.val) + (x.2.1.val + 1),
        Nat.add_pos_right _ (Nat.succ_pos _)⟩
      invFun := fun m ↦
        let m1 := PNat.natPred m
        let i : Fin (2 * N) := ⟨m1 % (2 * N), Nat.mod_lt m1 h2N⟩
        let t := m1 / (2 * N)
        ⟨t / (p i : ℕ), ⟨i, ⟨t % (p i : ℕ), Nat.mod_lt t (p i).pos⟩⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨q, ⟨i, j⟩⟩
        dsimp only
        let m : ℕ+ := ⟨2 * N * ((p i : ℕ) * q + j.val) + (i.val + 1),
          Nat.add_pos_right _ (Nat.succ_pos _)⟩
        have hm1 : PNat.natPred m = 2 * N * ((p i : ℕ) * q + j.val) + i.val := by
          simp [m, PNat.natPred]
        have hi : (⟨PNat.natPred m % (2 * N), Nat.mod_lt _ h2N⟩ : Fin (2 * N)) = i := by
          apply Fin.ext
          dsimp only
          rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        have ht : PNat.natPred m / (2 * N) = (p i : ℕ) * q + j.val := by
          rw [hm1, Nat.mul_add_div h2N, Nat.div_eq_of_lt i.isLt, add_zero]
        apply Prod.ext
        · change (PNat.natPred m / (2 * N)) / (p ⟨PNat.natPred m % (2 * N), _⟩ : ℕ) = q
          rw [hi, ht, Nat.mul_add_div (p i).pos, Nat.div_eq_of_lt j.isLt, add_zero]
        · have hsig : ∀ {i₁ i₂ : Fin (2 * N)} {j₁ : Fin (p i₁ : ℕ)} {j₂ : Fin (p i₂ : ℕ)},
              i₁ = i₂ → j₁.val = j₂.val →
              (⟨i₁, j₁⟩ : (k : Fin (2 * N)) × Fin (p k : ℕ)) = ⟨i₂, j₂⟩ := by
            intro i₁ i₂ j₁ j₂ hi' hj'
            subst hi'
            congr 1
            exact Fin.ext hj'
          refine hsig hi ?_
          change (PNat.natPred m / (2 * N)) % (p ⟨PNat.natPred m % (2 * N), _⟩ : ℕ) = j.val
          rw [hi, ht, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun m ↦ by
        apply PNat.eq
        dsimp only
        set m1 := PNat.natPred m
        let i : Fin (2 * N) := ⟨m1 % (2 * N), Nat.mod_lt m1 h2N⟩
        set t := m1 / (2 * N)
        have hmul1 : (p i : ℕ) * (t / (p i : ℕ)) + t % (p i : ℕ) = t := Nat.div_add_mod t (p i : ℕ)
        have hmul2 : 2 * N * t + i.val = m1 := Nat.div_add_mod m1 (2 * N)
        have hm : m1 + 1 = (m : ℕ) := by
          simp only [m1, PNat.natPred]
          exact Nat.sub_add_cancel m.pos
        calc
          2 * N * ((p i : ℕ) * (t / (p i : ℕ)) + t % (p i : ℕ)) + (i.val + 1)
              = 2 * N * t + i.val + 1 := by rw [hmul1]; ring
          _ = m1 + 1 := by rw [hmul2]
          _ = (m : ℕ) := hm }
  e1.trans (e2.trans (e3.trans e4))

/-- Block evaluation of `modBlockPerm`: in round `q` at slot
`finSigmaFinEquiv (n := fun k ↦ (p k : ℕ)) ⟨i, j⟩`, `modBlockPerm hN p` returns
`2 * N * (p i * q + j) + (i + 1)`. -/
theorem modBlockPerm_block_apply {N : ℕ} (hN : 0 < N) (p : Fin (2 * N) → ℕ+) (q : ℕ)
    (i : Fin (2 * N)) (j : Fin (p i : ℕ)) :
    modBlockPerm hN p
        (Nat.succPNat (modBlockPeriod p * q +
          (finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ)) ⟨i, j⟩).val)) =
      ⟨2 * N * ((p i : ℕ) * q + j.val) + (i.val + 1),
        Nat.add_pos_right _ (Nat.succ_pos _)⟩ := by
  let slot : Fin (modBlockPeriod p) :=
    finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ)) ⟨i, j⟩
  have hP : 0 < modBlockPeriod p := modBlockPeriod_pos hN p
  have h1 : PNat.natPred (Nat.succPNat (modBlockPeriod p * q + slot.val)) =
      modBlockPeriod p * q + slot.val := by
    simp [PNat.natPred]
  have hdiv : (modBlockPeriod p * q + slot.val) / modBlockPeriod p = q := by
    rw [Nat.mul_add_div hP, Nat.div_eq_of_lt slot.isLt, add_zero]
  have hmod : (modBlockPeriod p * q + slot.val) % modBlockPeriod p = slot.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt slot.isLt]
  have h3 : (finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm slot = ⟨i, j⟩ :=
    (finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm_apply_apply ⟨i, j⟩
  apply PNat.eq
  simp only [modBlockPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [h1]
  simp only [hdiv, hmod]
  change (⟨2 * N *
      ((p ((finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm slot).1 : ℕ) *
        q + ((finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm slot).2.val) +
      (((finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))).symm slot).1.val + 1),
      Nat.add_pos_right _ (Nat.succ_pos _)⟩ : ℕ+).val = _
  rw [h3]
  rfl

/-- Target limit value `log 2 + (1 / (2 * N)) * log (∏ p_{2k} / ∏ p_{2k+1})` for the
`p`-modular block rearrangement of the alternating harmonic series. -/
noncomputable def modBlockRearrangementValue {N : ℕ} (p : Fin (2 * N) → ℕ+) : ℝ :=
  Real.log 2 + (1 / (2 * (N : ℝ))) *
    Real.log ((∏ k : Fin N, (p ⟨2 * k.val, by have hk := k.isLt; omega⟩ : ℝ)) /
      (∏ k : Fin N, (p ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ : ℝ)))

/-- Defining equation for `modBlockRearrangementValue`. -/
theorem modBlockRearrangementValue_def {N : ℕ} (p : Fin (2 * N) → ℕ+) :
    modBlockRearrangementValue p =
      Real.log 2 + (1 / (2 * (N : ℝ))) *
        Real.log ((∏ k : Fin N, (p ⟨2 * k.val, by have hk := k.isLt; omega⟩ : ℝ)) /
          (∏ k : Fin N, (p ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ : ℝ))) :=
  rfl

private def finPairEquivFinTwoMul (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun kj := ⟨2 * kj.1.val + kj.2.val, by have hk := kj.1.isLt; have hj := kj.2.isLt; omega⟩
  invFun i := (⟨i.val / 2, by have hi := i.isLt; omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩)
  left_inv kj := by
    rcases kj with ⟨k, j⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp
    omega

/-- Signed-sum reformulation of `modBlockRearrangementValue`. -/
theorem modBlockRearrangementValue_eq_sum {N : ℕ} (p : Fin (2 * N) → ℕ+) :
    modBlockRearrangementValue p =
      Real.log 2 + (1 / (2 * (N : ℝ))) *
        ∑ i : Fin (2 * N), (-1 : ℝ) ^ i.val * Real.log (p i) := by
  rw [modBlockRearrangementValue_def]
  have hprod1_pos : 0 < ∏ k : Fin N, (p ⟨2 * k.val, by have hk := k.isLt; omega⟩ : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (p _).pos
  have hprod2_pos : 0 < ∏ k : Fin N, (p ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ : ℝ) :=
    Finset.prod_pos fun k _ ↦ Nat.cast_pos.mpr (p _).pos
  rw [Real.log_div hprod1_pos.ne' hprod2_pos.ne',
    Real.log_prod (fun k _ ↦ (Nat.cast_pos.mpr (p _).pos).ne'),
    Real.log_prod (fun k _ ↦ (Nat.cast_pos.mpr (p _).pos).ne'),
    ← Finset.sum_sub_distrib]
  congr 2
  symm
  rw [Fintype.sum_equiv (finPairEquivFinTwoMul N).symm _
    (fun kj ↦ (-1 : ℝ) ^ (finPairEquivFinTwoMul N kj).val *
      Real.log (p (finPairEquivFinTwoMul N kj))) (fun i ↦ by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  dsimp [finPairEquivFinTwoMul]
  have h0 : (-1 : ℝ) ^ (2 * k.val) = 1 := by
    rw [pow_mul]
    norm_num
  have h1 : (-1 : ℝ) ^ (2 * k.val + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [h0, h1]
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]

private lemma sum_fin_two_mul_neg_one_pow (N : ℕ) :
    ∑ i : Fin (2 * N), (-1 : ℝ) ^ i.val = 0 := by
  rw [Fintype.sum_equiv (finPairEquivFinTwoMul N).symm _
    (fun kj ↦ (-1 : ℝ) ^ (finPairEquivFinTwoMul N kj).val) (fun i ↦ by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  dsimp [finPairEquivFinTwoMul]
  rw [pow_add, pow_mul]
  norm_num

/-- `0`-indexed block rearrangement of the alternating harmonic series induced by
`modBlockPerm hN p` converges to `modBlockRearrangementValue p`. -/
theorem tendsto_sum_range_modBlockPerm {N : ℕ} (hN : 0 < N) (p : Fin (2 * N) → ℕ+) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M,
      (-1 : ℝ) ^ ((modBlockPerm hN p n.succPNat : ℕ) + 1) /
        (modBlockPerm hN p n.succPNat : ℝ))
      atTop (𝓝 (modBlockRearrangementValue p)) := by
  let φ := modBlockPerm hN p
  let P := modBlockPeriod p
  have hP : 0 < P := modBlockPeriod_pos hN p
  rw [Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks (tendsto_perm_altHarmonic φ) hP]
  let ι := (i : Fin (2 * N)) × Fin (p i : ℕ)
  let α : ι → ℝ := fun x ↦ 2 * (N : ℝ) * (p x.1 : ℝ)
  let β : ι → ℝ := fun x ↦ 2 * (N : ℝ) * (x.2.val : ℝ) + ((x.1.val : ℝ) + 1)
  let c : ι → ℝ := fun x ↦ (-1 : ℝ) ^ x.1.val
  have hα_pos : ∀ x : ι, 0 < α x := fun x ↦ by
    dsimp [α]
    have h1 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h2 : (0 : ℝ) < p x.1 := Nat.cast_pos.mpr (p x.1).pos
    positivity
  have hβ_pos : ∀ x : ι, 0 < β x := fun x ↦ by
    dsimp [β]
    positivity
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hbal : ∑ x : ι, c x / α x = 0 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : Fin (2 * N),
        ∑ j : Fin (p i : ℕ), c ⟨i, j⟩ / α ⟨i, j⟩ = (-1 : ℝ) ^ i.val / (2 * (N : ℝ)) := by
      intro i
      dsimp [c, α]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hpi0 : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p i).pos.ne'
      field_simp
    simp_rw [hinner, div_eq_mul_inv, ← Finset.sum_mul, sum_fin_two_mul_neg_one_pow, zero_mul]
  have hrat := (Real.hasSum_ratBlock_series hα_pos hβ_pos hbal).tendsto_sum_nat
  have hblock_eq :
      (fun M : ℕ ↦ ∑ q ∈ Finset.range M, ∑ x : ι, c x / (α x * q + β x)) =
      (fun M : ℕ ↦ ∑ q ∈ Finset.range M, ∑ r ∈ Finset.range P,
        (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + r)) : ℕ) + 1) /
          (φ (Nat.succPNat (P * q + r)) : ℝ)) := by
    ext M
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
      (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + r)) : ℕ) + 1) /
        (φ (Nat.succPNat (P * q + r)) : ℝ))]
    symm
    let eSig := finSigmaFinEquiv (n := fun k : Fin (2 * N) ↦ (p k : ℕ))
    rw [show ∑ r : Fin P,
        (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + r.val)) : ℕ) + 1) /
          (φ (Nat.succPNat (P * q + r.val)) : ℝ) =
        ∑ r : Fin (∑ k : Fin (2 * N), (p k : ℕ)),
          (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + r.val)) : ℕ) + 1) /
            (φ (Nat.succPNat (P * q + r.val)) : ℝ) from rfl]
    rw [Fintype.sum_equiv eSig.symm
      (fun r : Fin (∑ k : Fin (2 * N), (p k : ℕ)) ↦
        (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + r.val)) : ℕ) + 1) /
          (φ (Nat.succPNat (P * q + r.val)) : ℝ))
      (fun x : ι ↦
        (-1 : ℝ) ^ ((φ (Nat.succPNat (P * q + (eSig x).val)) : ℕ) + 1) /
          (φ (Nat.succPNat (P * q + (eSig x).val)) : ℝ))
      (fun r ↦ by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases x with ⟨i, j⟩
    have happ : φ (Nat.succPNat (P * q + (eSig ⟨i, j⟩).val)) =
        ⟨2 * N * ((p i : ℕ) * q + j.val) + (i.val + 1),
          Nat.add_pos_right _ (Nat.succ_pos _)⟩ :=
      modBlockPerm_block_apply hN p q i j
    rw [happ, PNat.mk_coe]
    have hpow : (-1 : ℝ) ^ (2 * N * ((p i : ℕ) * q + j.val) + (i.val + 1) + 1) =
        (-1 : ℝ) ^ i.val := by
      rw [show 2 * N * ((p i : ℕ) * q + j.val) + (i.val + 1) + 1 =
          2 * (N * ((p i : ℕ) * q + j.val) + 1) + i.val by ring, pow_add, pow_mul]
      norm_num
    rw [hpow]
    dsimp [c, α, β]
    push_cast
    ring_nf
  have hval :
      - ∑ x : ι, (c x / α x) * Real.digamma (β x / α x) = modBlockRearrangementValue p := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : Fin (2 * N),
        ∑ j : Fin (p i : ℕ), (c ⟨i, j⟩ / α ⟨i, j⟩) * Real.digamma (β ⟨i, j⟩ / α ⟨i, j⟩) =
          ((-1 : ℝ) ^ i.val / (2 * (N : ℝ))) *
            (Real.digamma (((i.val : ℝ) + 1) / (2 * (N : ℝ))) - Real.log (p i : ℝ)) := by
      intro i
      dsimp [c, α, β]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Real.digamma ((2 * (N : ℝ) * (j : ℝ) + ((i.val : ℝ) + 1)) /
          (2 * (N : ℝ) * (p i : ℝ))))]
      have hpi0 : (p i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p i).pos.ne'
      have hshift :
          ∑ j ∈ Finset.range (p i : ℕ),
              Real.digamma ((2 * (N : ℝ) * (j : ℝ) + ((i.val : ℝ) + 1)) /
                (2 * (N : ℝ) * (p i : ℝ))) =
            ∑ j ∈ Finset.range (p i : ℕ),
              Real.digamma (((i.val : ℝ) + 1) / (2 * (N : ℝ) * (p i : ℝ)) +
                (j : ℝ) / (p i : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        field_simp
        ring
      rw [hshift, Real.sum_range_digamma_add_div_of_pos (p i).pos
        (by positivity : 0 < ((i.val : ℝ) + 1) / (2 * (N : ℝ) * (p i : ℝ)))]
      rw [show (p i : ℝ) * (((i.val : ℝ) + 1) / (2 * (N : ℝ) * (p i : ℝ))) =
          ((i.val : ℝ) + 1) / (2 * (N : ℝ)) by field_simp]
      field_simp
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, neg_sub]
    have hdig :
        - ∑ i : Fin (2 * N), ((-1 : ℝ) ^ i.val / (2 * (N : ℝ))) *
            Real.digamma (((i.val : ℝ) + 1) / (2 * (N : ℝ))) = Real.log 2 := by
      have hcor := Real.sum_Icc_alternating_digamma_eq_log_two hN
      rw [← hcor, Finset.sum_Icc_one_eq_sum_range, Finset.mul_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        (1 / (2 * (N : ℝ))) * ((-1 : ℝ) ^ (i + 1) *
          Real.digamma (((i + 1 : ℕ) : ℝ) / (2 * (N : ℝ)))))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      rw [pow_succ]
      ring
    have hlog :
        ∑ i : Fin (2 * N), ((-1 : ℝ) ^ i.val / (2 * (N : ℝ))) * Real.log (p i : ℝ) =
          (1 / (2 * (N : ℝ))) * ∑ i : Fin (2 * N), (-1 : ℝ) ^ i.val * Real.log (p i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [sub_eq_add_neg, add_comm, hdig, hlog, ← modBlockRearrangementValue_eq_sum]
  rw [hblock_eq, hval] at hrat
  exact hrat

/-- `1`-indexed block rearrangement of the alternating harmonic series induced by
`modBlockPerm hN p` converges to `modBlockRearrangementValue p`. -/
theorem tendsto_modBlockPerm {N : ℕ} (hN : 0 < N) (p : Fin (2 * N) → ℕ+) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ ((modBlockPerm hN p n.toPNat' : ℕ) + 1) /
        (modBlockPerm hN p n.toPNat' : ℝ))
      atTop (𝓝 (modBlockRearrangementValue p)) :=
  tendsto_sum_Icc_one_of_sum_range (tendsto_sum_range_modBlockPerm hN p)

/-! ### 3. Knopp's `(p₁, p₂)` Specialization and the `(1, 4)` Rearrangement (Section 2.2(C)–(D)) -/

/-- Explicit bijection on `ℕ+` implementing Knopp's `(p₁, p₂)` rearrangement: take `p₁`
consecutive unused odd positive integers, then `p₂` consecutive unused even positive integers,
and repeat. -/
def knoppPerm (p₁ p₂ : ℕ+) : Equiv.Perm ℕ+ :=
  modBlockPerm (by norm_num : 0 < 1) ![p₁, p₂]

/-- Defining equation for `knoppPerm`. -/
theorem knoppPerm_def (p₁ p₂ : ℕ+) :
    knoppPerm p₁ p₂ = modBlockPerm (by norm_num : 0 < 1) ![p₁, p₂] :=
  rfl

/-- Specialization of `modBlockRearrangementValue` to `N = 1` and `![p₁, p₂]`. -/
theorem modBlockRearrangementValue_two (p₁ p₂ : ℕ+) :
    modBlockRearrangementValue (N := 1) ![p₁, p₂] =
      Real.log 2 + Real.log ((p₁ : ℝ) / p₂) / 2 := by
  rw [modBlockRearrangementValue_def]
  simp only [Fin.prod_univ_one, Fin.val_zero, mul_zero, zero_add, Fin.mk_zero,
    Fin.isValue, Matrix.cons_val_zero, Nat.cast_one]
  change Real.log 2 + 1 / (2 * 1) * Real.log ((p₁ : ℝ) / (![p₁, p₂] ⟨1, by decide⟩ : ℝ)) = _
  have h1 : (![p₁, p₂] : Fin 2 → ℕ+) ⟨1, by decide⟩ = p₂ := rfl
  rw [h1]
  ring

/-- Convergence of the alternating harmonic series rearranged by `knoppPerm p₁ p₂` to
`Real.log 2 + Real.log (p₁ / p₂) / 2`. -/
theorem tendsto_knoppPerm (p₁ p₂ : ℕ+) :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ ((knoppPerm p₁ p₂ n.toPNat' : ℕ) + 1) /
        (knoppPerm p₁ p₂ n.toPNat' : ℝ))
      atTop (𝓝 (Real.log 2 + Real.log ((p₁ : ℝ) / p₂) / 2)) := by
  rw [← modBlockRearrangementValue_two p₁ p₂]
  exact tendsto_modBlockPerm (by norm_num : 0 < 1) ![p₁, p₂]

/-- Explicit `q`-th block sum for `knoppPerm 1 4`:
`1 / (2q + 1) - 1 / (8q + 2) - 1 / (8q + 4) - 1 / (8q + 6) - 1 / (8q + 8)`. -/
theorem knoppPerm_one_four_block_terms (q : ℕ) :
    ∑ r ∈ Finset.range 5,
        (-1 : ℝ) ^ ((knoppPerm 1 4 (Nat.succPNat (5 * q + r)) : ℕ) + 1) /
          (knoppPerm 1 4 (Nat.succPNat (5 * q + r)) : ℝ) =
      1 / (2 * (q : ℝ) + 1) - 1 / (8 * (q : ℝ) + 2) - 1 / (8 * (q : ℝ) + 4) -
        1 / (8 * (q : ℝ) + 6) - 1 / (8 * (q : ℝ) + 8) := by
  have hper : modBlockPeriod (N := 1) (![1, 4] : Fin 2 → ℕ+) = 5 := by
    rw [modBlockPeriod_def, Fin.sum_univ_two]
    decide
  let p : Fin (2 * 1) → ℕ+ := ![1, 4]
  let nFn : Fin 2 → ℕ := fun k ↦ (p k : ℕ)
  have hslot0 : (finSigmaFinEquiv (n := nFn) ⟨0, ⟨0, by decide⟩⟩).val = 0 := by decide
  have hslot1 : (finSigmaFinEquiv (n := nFn) ⟨1, ⟨0, by decide⟩⟩).val = 1 := by decide
  have hslot2 : (finSigmaFinEquiv (n := nFn) ⟨1, ⟨1, by decide⟩⟩).val = 2 := by decide
  have hslot3 : (finSigmaFinEquiv (n := nFn) ⟨1, ⟨2, by decide⟩⟩).val = 3 := by decide
  have hslot4 : (finSigmaFinEquiv (n := nFn) ⟨1, ⟨3, by decide⟩⟩).val = 4 := by decide
  have hk0 : knoppPerm 1 4 (Nat.succPNat (5 * q + 0)) =
      ⟨2 * q + 1, Nat.succ_pos _⟩ := by
    rw [knoppPerm_def]
    have happ := modBlockPerm_block_apply (by norm_num : 0 < 1) p q 0 ⟨0, by decide⟩
    rw [hper, hslot0] at happ
    rw [happ]
    apply PNat.eq
    simp [p]
  have hk1 : knoppPerm 1 4 (Nat.succPNat (5 * q + 1)) =
      ⟨8 * q + 2, Nat.succ_pos _⟩ := by
    rw [knoppPerm_def]
    have happ := modBlockPerm_block_apply (by norm_num : 0 < 1) p q 1 ⟨0, by decide⟩
    rw [hper, hslot1] at happ
    rw [happ]
    apply PNat.eq
    simp [p]
    ring
  have hk2 : knoppPerm 1 4 (Nat.succPNat (5 * q + 2)) =
      ⟨8 * q + 4, Nat.succ_pos _⟩ := by
    rw [knoppPerm_def]
    have happ := modBlockPerm_block_apply (by norm_num : 0 < 1) p q 1 ⟨1, by decide⟩
    rw [hper, hslot2] at happ
    rw [happ]
    apply PNat.eq
    simp [p]
    ring
  have hk3 : knoppPerm 1 4 (Nat.succPNat (5 * q + 3)) =
      ⟨8 * q + 6, Nat.succ_pos _⟩ := by
    rw [knoppPerm_def]
    have happ := modBlockPerm_block_apply (by norm_num : 0 < 1) p q 1 ⟨2, by decide⟩
    rw [hper, hslot3] at happ
    rw [happ]
    apply PNat.eq
    simp [p]
    ring
  have hk4 : knoppPerm 1 4 (Nat.succPNat (5 * q + 4)) =
      ⟨8 * q + 8, Nat.succ_pos _⟩ := by
    rw [knoppPerm_def]
    have happ := modBlockPerm_block_apply (by norm_num : 0 < 1) p q 1 ⟨3, by decide⟩
    rw [hper, hslot4] at happ
    rw [happ]
    apply PNat.eq
    simp [p]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  rw [hk0, hk1, hk2, hk3, hk4]
  simp only [PNat.mk_coe]
  have hp0 : (-1 : ℝ) ^ (2 * q + 1 + 1) = 1 := by
    rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, pow_mul]
    norm_num
  have hp1 : (-1 : ℝ) ^ (8 * q + 2 + 1) = -1 := by
    rw [show 8 * q + 2 + 1 = 2 * (4 * q + 1) + 1 by ring, pow_add, pow_mul]
    norm_num
  have hp2 : (-1 : ℝ) ^ (8 * q + 4 + 1) = -1 := by
    rw [show 8 * q + 4 + 1 = 2 * (4 * q + 2) + 1 by ring, pow_add, pow_mul]
    norm_num
  have hp3 : (-1 : ℝ) ^ (8 * q + 6 + 1) = -1 := by
    rw [show 8 * q + 6 + 1 = 2 * (4 * q + 3) + 1 by ring, pow_add, pow_mul]
    norm_num
  have hp4 : (-1 : ℝ) ^ (8 * q + 8 + 1) = -1 := by
    rw [show 8 * q + 8 + 1 = 2 * (4 * q + 4) + 1 by ring, pow_add, pow_mul]
    norm_num
  rw [hp0, hp1, hp2, hp3, hp4]
  push_cast
  ring

/-- The `(1, 4)` Knopp rearrangement `knoppPerm 1 4` of the alternating harmonic series
converges to `0` (proved via `tendsto_knoppPerm`). -/
theorem tendsto_knoppPerm_one_four :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ ((knoppPerm 1 4 n.toPNat' : ℕ) + 1) /
        (knoppPerm 1 4 n.toPNat' : ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_knoppPerm 1 4
  have hval : Real.log 2 + Real.log (((1 : ℕ+) : ℝ) / ((4 : ℕ+) : ℝ)) / 2 = 0 := by
    rw [show ((1 : ℕ+) : ℝ) / ((4 : ℕ+) : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num,
      Real.log_inv, Real.log_pow]
    norm_num
    ring
  rwa [hval] at h

private lemma sum_range_knopp_one_four_eq_harmonic (M : ℕ) :
    ∑ q ∈ Finset.range (M + 1),
        (1 / (2 * (q : ℝ) + 1) - 1 / (8 * (q : ℝ) + 2) - 1 / (8 * (q : ℝ) + 4) -
          1 / (8 * (q : ℝ) + 6) - 1 / (8 * (q : ℝ) + 8)) =
      ((harmonic (2 * M + 1) : ℚ) : ℝ) - (1 / 2 : ℝ) * ((harmonic M : ℚ) : ℝ) -
        (1 / 2 : ℝ) * ((harmonic (4 * M + 4) : ℚ) : ℝ) := by
  induction M with
  | zero =>
    norm_num [harmonic_succ, harmonic_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by ring,
      show 4 * (M + 1) + 4 = (4 * M + 4) + 1 + 1 + 1 + 1 by ring]
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (M : ℝ) + 3 ≠ 0 := by positivity
    have h3 : 4 * (M : ℝ) + 5 ≠ 0 := by positivity
    have h4 : 4 * (M : ℝ) + 6 ≠ 0 := by positivity
    have h5 : 4 * (M : ℝ) + 7 ≠ 0 := by positivity
    have h6 : 4 * (M : ℝ) + 8 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Independent direct proof (without digamma) that the `(1, 4)` rearrangement `knoppPerm 1 4`
converges to `0`, canceling Euler–Mascheroni constants `γ - γ/2 - γ/2 + log 1 = 0`. -/
theorem tendsto_knoppPerm_one_four_direct :
    Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ ((knoppPerm 1 4 n.toPNat' : ℕ) + 1) /
        (knoppPerm 1 4 n.toPNat' : ℝ))
      atTop (𝓝 0) := by
  refine tendsto_sum_Icc_one_of_sum_range ?_
  rw [Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks
    (tendsto_perm_altHarmonic (knoppPerm 1 4)) (by norm_num : 0 < 5)]
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have hrew :
      (fun M : ℕ ↦ ∑ q ∈ Finset.range (M + 1), ∑ r ∈ Finset.range 5,
        (-1 : ℝ) ^ ((knoppPerm 1 4 (Nat.succPNat (5 * q + r)) : ℕ) + 1) /
          (knoppPerm 1 4 (Nat.succPNat (5 * q + r)) : ℝ)) =
      fun M : ℕ ↦ ((harmonic (2 * M + 1) : ℚ) : ℝ) -
        (1 / 2 : ℝ) * ((harmonic M : ℚ) : ℝ) -
        (1 / 2 : ℝ) * ((harmonic (4 * M + 4) : ℚ) : ℝ) := by
    ext M
    simp_rw [knoppPerm_one_four_block_terms]
    exact sum_range_knopp_one_four_eq_harmonic M
  rw [hrew]
  have h1 : Tendsto (fun M : ℕ ↦ ((harmonic (2 * M + 1) : ℚ) : ℝ) -
        Real.log ((2 * M + 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp
      (tendsto_atTop_mono (fun M : ℕ ↦ by dsimp; omega) tendsto_id)
  have h2 : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * (((harmonic M : ℚ) : ℝ) - Real.log (M : ℝ)))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.eulerMascheroniConstant)) :=
    Real.tendsto_harmonic_sub_log.const_mul (1 / 2 : ℝ)
  have h3 : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * (((harmonic (4 * M + 4) : ℚ) : ℝ) -
        Real.log ((4 * M + 4 : ℕ) : ℝ)))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.eulerMascheroniConstant)) :=
    (Real.tendsto_harmonic_sub_log.comp
      (tendsto_atTop_mono (fun M : ℕ ↦ by dsimp; omega) tendsto_id)).const_mul (1 / 2 : ℝ)
  have hratio : Tendsto (fun M : ℕ ↦
        (2 * (M : ℝ) + 1) / (2 * Real.sqrt ((M : ℝ) ^ 2 + M)))
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hnum : Tendsto (fun M : ℕ ↦ (2 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.add hinv
    have hden : Tendsto (fun M : ℕ ↦ 2 * Real.sqrt (1 + 1 / (M : ℝ))) atTop (𝓝 2) := by
      have hs : Tendsto (fun M : ℕ ↦ Real.sqrt (1 + 1 / (M : ℝ))) atTop (𝓝 (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp (by simpa using tendsto_const_nhds.add hinv)
      simpa [Real.sqrt_one] using hs.const_mul 2
    have hdiv := hnum.div hden (by norm_num)
    rw [div_self (by norm_num)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsq : Real.sqrt ((M : ℝ) ^ 2 + M) = (M : ℝ) * Real.sqrt (1 + 1 / (M : ℝ)) := by
      rw [show (M : ℝ) ^ 2 + M = (M : ℝ) ^ 2 * (1 + 1 / (M : ℝ)) by field_simp,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMpos.le]
    dsimp only [Pi.div_apply]
    rw [hsq]
    have hsqrt_ne : Real.sqrt (1 + 1 / (M : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  have hlog : Tendsto (fun M : ℕ ↦
        Real.log ((2 * (M : ℝ) + 1) / (2 * Real.sqrt ((M : ℝ) ^ 2 + M))))
      atTop (𝓝 0) := by
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simpa [Function.comp_def, Real.log_one] using hcomp
  have hcomb := ((h1.sub h2).sub h3).add hlog
  have hlim0 :
      Real.eulerMascheroniConstant - (1 / 2 : ℝ) * Real.eulerMascheroniConstant -
        (1 / 2 : ℝ) * Real.eulerMascheroniConstant + 0 = 0 := by ring
  rw [hlim0] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h2M1_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have h4M4_pos : (0 : ℝ) < 4 * (M : ℝ) + 4 := by positivity
  have hsqrt_pos : (0 : ℝ) < 2 * Real.sqrt ((M : ℝ) ^ 2 + M) := by positivity
  have hlog_eq : Real.log ((2 * (M : ℝ) + 1) / (2 * Real.sqrt ((M : ℝ) ^ 2 + M))) =
      Real.log ((2 * M + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ) -
        (1 / 2 : ℝ) * Real.log ((4 * M + 4 : ℕ) : ℝ) := by
    have hsq_eq : Real.log (2 * Real.sqrt ((M : ℝ) ^ 2 + M)) =
        (1 / 2 : ℝ) * (Real.log (M : ℝ) + Real.log ((4 * M + 4 : ℕ) : ℝ)) := by
      have hpow : (2 * Real.sqrt ((M : ℝ) ^ 2 + M)) ^ 2 = (M : ℝ) * ((4 * M + 4 : ℕ) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast
        ring
      have hlog_sq : 2 * Real.log (2 * Real.sqrt ((M : ℝ) ^ 2 + M)) =
          Real.log (M : ℝ) + Real.log ((4 * M + 4 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) * Real.log (2 * Real.sqrt ((M : ℝ) ^ 2 + M)) =
            ((2 : ℕ) : ℝ) * Real.log (2 * Real.sqrt ((M : ℝ) ^ 2 + M)) by norm_num,
          ← Real.log_pow, hpow, Real.log_mul hMpos.ne' (by push_cast; exact h4M4_pos.ne')]
      linarith
    rw [Real.log_div h2M1_pos.ne' hsqrt_pos.ne', hsq_eq]
    push_cast
    ring
  rw [hlog_eq]
  ring

end Papers.arxiv_2107_01364
