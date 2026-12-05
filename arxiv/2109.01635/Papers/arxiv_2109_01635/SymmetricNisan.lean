module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.Prelims

import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.Freedman
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nisan PRG Subsampling, Bernstein Concentration, and Random Boundary Shifts

This module provides the pseudorandom subsampling and probabilistic primitives for Section 4 and
Appendix A of Braverman–Wei–Zhou (`arXiv:2109.01635`):
- Finite-sample Bernstein concentration for averages of i.i.d. `{0, 1}` variables on uniform
  finite product spaces (`dens_avg_bernoulli_far_le`), proved directly from
  `Cslib.Probability.PMF.seqProcess_bernstein_abs_sub_ge_le`;
- Uniform bit-string subsampling (`bitSubsampleSet`) and exact sampling density bounds
  (`dens_bitSubsample_hit_le`, `dens_bitSubsample_good_ge`);
- Small-width read-once branching programs (`upperSubsampleProgram`, `lowerSubsampleProgram`)
  deciding the stream-order-invariant active-window subsampling events of Appendix A
  (`main.tex:885-910`), fooled by `Cslib.Crypto.PRG.Nisan.bitGenerator`
  (`dens_nisanSubsample_hit_le`, `dens_nisanSubsample_good_ge`);
- Random boundary-shift Markov lemma (`dens_bad_boundary_shift_le`).
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib Cslib.BranchingPrograms Cslib.Crypto.PRG Cslib.Crypto.PRG.Nisan Cslib.Probability
  Finset
open scoped BigOperators ENNReal NNReal

/-! ### Bernstein concentration on finite product spaces -/

private theorem seqProcess_const_uniformOfFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω] (R : ℕ) :
    PMF.seqProcess (fun (_ : ℕ) (_ : Fin _ → Ω) ↦ PMF.uniformOfFintype Ω) R =
      PMF.uniformOfFintype (Fin R → Ω) := by
  ext v
  rw [PMF.seqProcess_apply]
  simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Nat.cast_pow, ENNReal.inv_pow]

/-- Finite-sample Bernstein concentration for averages of `R` i.i.d. `{0, 1}` events `E` on a
nonempty finite type `Ω`: letting `q = dens {ω | E ω}` and `M = max q m₀`,
the probability that `|(∑ r, 1[E (v r)]) / R - q| ≥ δ * M` is at most
`2 * exp(-δ² * R * m₀ / (2 + 2 δ / 3))`. -/
theorem dens_avg_bernoulli_far_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (E : Ω → Prop) [DecidablePred E] {R : ℕ} (hR : 1 ≤ R) {m₀ δ : ℝ}
    (hm₀ : 0 < m₀) (hδ : 0 ≤ δ) :
    let q : ℝ := (dens (Finset.univ.filter E) : ℝ)
    let M : ℝ := max q m₀
    (dens (Finset.univ.filter fun v : Fin R → Ω ↦
        δ * M ≤ |(∑ r : Fin R, if E (v r) then (1 : ℝ) else 0) / (R : ℝ) - q|) : ℝ) ≤
      2 * Real.exp (-(δ ^ 2 * (R : ℝ) * m₀) / (2 + 2 * δ / 3)) := by
  classical
  set q : ℝ := (dens (Finset.univ.filter E) : ℝ)
  set M : ℝ := max q m₀
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    rw [Finset.nnratCast_dens, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast Finset.card_le_univ _
  have hM_pos : 0 < M := lt_of_lt_of_le hm₀ (le_max_right q m₀)
  have hq_le_M : q ≤ M := le_max_left q m₀
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  let step : ∀ t : ℕ, (Fin t → Ω) → PMF Ω := fun _ _ ↦ PMF.uniformOfFintype Ω
  let X : ∀ k : ℕ, (Fin k → Ω) → ℝ := fun k h ↦
    ∑ r : Fin k, ((if E (h r) then (1 : ℝ) else 0) - q)
  have hdiff : ∀ (k : ℕ) (h : Fin k → Ω) (a : Ω),
      X (k + 1) (Fin.snoc h a) - X k h = (if E a then (1 : ℝ) else 0) - q := by
    intro k h a
    simp only [X, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_sub_cancel_left]
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hprob_eq : ∀ a : Ω, ((PMF.uniformOfFintype Ω) a).toReal = (Fintype.card Ω : ℝ)⁻¹ := by
    intro a
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hq_sum :
      ∑ a : Ω, ((PMF.uniformOfFintype Ω) a).toReal * (if E a then (1 : ℝ) else 0) = q := by
    simp_rw [hprob_eq]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_eq_div]
    simp [q, Finset.nnratCast_dens]
  have hmean : ∀ k, k < R → ∀ h ∈ (PMF.seqProcess step k).support,
      ∑' a : Ω, (step k h a).toReal * (X (k + 1) (Fin.snoc h a) - X k h) = 0 := by
    intro k _ h _
    rw [tsum_fintype]
    simp_rw [hdiff, step, mul_sub]
    rw [Finset.sum_sub_distrib, hq_sum]
    simp_rw [hprob_eq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard_pos.ne', one_mul, sub_self]
  have hbdd : ∀ k, k < R → ∀ h ∈ (PMF.seqProcess step k).support,
      ∀ a ∈ (step k h).support, |X (k + 1) (Fin.snoc h a) - X k h| ≤ 1 := by
    intro k _ h _ a _
    rw [hdiff]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hvar : ∀ k, k < R → ∀ h ∈ (PMF.seqProcess step k).support,
      ∑' a : Ω, (step k h a).toReal * (X (k + 1) (Fin.snoc h a) - X k h) ^ 2 ≤ M := by
    intro k _ h _
    rw [tsum_fintype]
    simp_rw [hdiff, step]
    have hsq : ∀ a : Ω, ((if E a then (1 : ℝ) else 0) - q) ^ 2 =
        (1 - 2 * q) * (if E a then (1 : ℝ) else 0) + q ^ 2 := by
      intro a; split_ifs <;> ring
    simp_rw [hsq, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ a : Ω, ((PMF.uniformOfFintype Ω) a).toReal *
        ((1 - 2 * q) * if E a then (1 : ℝ) else 0) = (1 - 2 * q) * q := by
      have : ∀ a : Ω, ((PMF.uniformOfFintype Ω) a).toReal *
          ((1 - 2 * q) * if E a then (1 : ℝ) else 0) =
          (1 - 2 * q) * (((PMF.uniformOfFintype Ω) a).toReal * if E a then (1 : ℝ) else 0) :=
        fun a ↦ by ring
      simp_rw [this, ← Finset.mul_sum, hq_sum]
    have h2 : ∑ a : Ω, ((PMF.uniformOfFintype Ω) a).toReal * q ^ 2 = q ^ 2 := by
      simp_rw [hprob_eq]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hcard_pos.ne', one_mul]
    rw [h1, h2]
    nlinarith [sq_nonneg q]
  have hbern := PMF.seqProcess_bernstein_abs_sub_ge_le step X (fun _ ↦ M)
    zero_le_one (show 0 ≤ δ * (R : ℝ) * M by positivity) R (fun _ _ ↦ hM_pos.le)
    hmean hbdd hvar
  have hX0 : X 0 Fin.elim0 = 0 := by simp [X]
  have hmeas_eq : ((PMF.seqProcess step R).toOuterMeasure
      {v : Fin R → Ω | δ * (R : ℝ) * M ≤ |X R v - X 0 Fin.elim0|}).toReal =
      (dens (Finset.univ.filter fun v : Fin R → Ω ↦
        δ * M ≤ |(∑ r : Fin R, if E (v r) then (1 : ℝ) else 0) / (R : ℝ) - q|) : ℝ) := by
    rw [seqProcess_const_uniformOfFintype, hX0]
    have hset_eq : {v : Fin R → Ω | δ * (R : ℝ) * M ≤ |X R v - 0|} =
        (↑(Finset.univ.filter fun v : Fin R → Ω ↦
          δ * M ≤ |(∑ r : Fin R, if E (v r) then (1 : ℝ) else 0) / (R : ℝ) - q|) :
          Set (Fin R → Ω)) := by
      ext v
      simp only [Set.mem_ofPred_eq, sub_zero, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      have hX_eq : X R v =
          (R : ℝ) * ((∑ r : Fin R, if E (v r) then (1 : ℝ) else 0) / (R : ℝ) - q) := by
        simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hR_pos.ne']
      rw [hX_eq, abs_mul, abs_of_pos hR_pos]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    rw [hset_eq, PMF.toOuterMeasure_apply_finset, Finset.nnratCast_dens]
    simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
  rw [hmeas_eq] at hbern
  refine hbern.trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have hsum_M : ∑ _k ∈ Finset.range R, M = (R : ℝ) * M := by simp [Finset.sum_const]
  rw [hsum_M]
  have hdenom_pos : 0 < 2 * ((R : ℝ) * M + 1 * (δ * (R : ℝ) * M) / 3) := by positivity
  have h1 : -(δ * (R : ℝ) * M) ^ 2 / (2 * ((R : ℝ) * M + 1 * (δ * (R : ℝ) * M) / 3)) =
      -(δ ^ 2 * (R : ℝ) * M) / (2 + 2 * δ / 3) := by
    have hRM : (R : ℝ) * M ≠ 0 := (mul_pos hR_pos hM_pos).ne'
    have h2 : 2 * ((R : ℝ) * M + 1 * (δ * (R : ℝ) * M) / 3) =
        ((R : ℝ) * M) * (2 + 2 * δ / 3) := by ring
    rw [h2]
    field_simp [hRM]
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle : m₀ ≤ M := le_max_right q m₀
  have hmul : δ ^ 2 * (R : ℝ) * m₀ ≤ δ ^ 2 * (R : ℝ) * M :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

/-! ### Bit-string subsampling and exact uniform-bit densities -/

/-- The subset of universe items `Fin n` selected by a bit string `y : BitString L` at subsampling
level `h` (`n * h ≤ L`): item `j` is sampled iff all `h` bits in its block `[j*h, (j+1)*h)` are
`true`. (For `h = 0`, every item is sampled.) -/
def bitSubsampleSet {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (y : BitString L) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    ∀ b : Fin h, y ⟨j.val * h + b.val, by
      have hj : j.val + 1 ≤ n := j.isLt
      have h1 : (j.val + 1) * h ≤ n * h := Nat.mul_le_mul_right h hj
      have hb : b.val < h := b.isLt
      have h2 : j.val * h + b.val < (j.val + 1) * h := by rw [Nat.add_mul, one_mul]; omega
      omega⟩ = true

theorem mem_bitSubsampleSet_iff {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (y : BitString L)
    (j : Fin n) :
    j ∈ bitSubsampleSet n h hnh y ↔
      ∀ b : Fin h, y ⟨j.val * h + b.val, by
        have hj : j.val + 1 ≤ n := j.isLt
        have h1 : (j.val + 1) * h ≤ n * h := Nat.mul_le_mul_right h hj
        have hb : b.val < h := b.isLt
        have h2 : j.val * h + b.val < (j.val + 1) * h := by rw [Nat.add_mul, one_mul]; omega
        omega⟩ = true := by
  simp [bitSubsampleSet]

/-- The subset of `Fin n` selected by Nisan's PRG `bitGenerator n_b k_prg z` at level `h`. -/
def nisanSubsampleSet (n_b k_prg n h : ℕ) (hnh : n * h ≤ 2 ^ k_prg * n_b)
    (z : BitSeed n_b k_prg) : Finset (Fin n) :=
  bitSubsampleSet n h hnh (bitGenerator n_b k_prg z)

theorem nisanSubsampleSet_eq (n_b k_prg n h : ℕ) (hnh : n * h ≤ 2 ^ k_prg * n_b)
    (z : BitSeed n_b k_prg) :
    nisanSubsampleSet n_b k_prg n h hnh z = bitSubsampleSet n h hnh (bitGenerator n_b k_prg z) := by
  rfl

/-- Exact density of `{y : BitString L | ∀ t ∈ S, y t = true}` is `2 ^ (-|S|)`. -/
private theorem dens_bitString_allTrue {L : ℕ} (S : Finset (Fin L)) :
    (dens (Finset.univ.filter fun y : BitString L ↦ ∀ t ∈ S, y t = true) : ℝ) =
      (1 / 2 : ℝ) ^ S.card := by
  rw [Finset.nnratCast_dens]
  have hcard : (Finset.univ.filter fun y : BitString L ↦ ∀ t ∈ S, y t = true).card =
      2 ^ (L - S.card) := by
    have e : {y : BitString L // ∀ t ∈ S, y t = true} ≃ ({t : Fin L // t ∉ S} → Bool) :=
      { toFun := fun y t ↦ y.val t.val
        invFun := fun f ↦ ⟨fun t ↦ if ht : t ∈ S then true else f ⟨t, ht⟩, fun t ht ↦ by simp [ht]⟩
        left_inv := fun y ↦ by
          ext t
          by_cases ht : t ∈ S
          · simp [ht, y.property t ht]
          · simp [ht]
        right_inv := fun f ↦ by
          ext ⟨t, ht⟩
          simp [ht] }
    have h1 : (Finset.univ.filter fun y : BitString L ↦ ∀ t ∈ S, y t = true).card =
        Fintype.card {y : BitString L // ∀ t ∈ S, y t = true} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have htot : Fintype.card (BitString L) = 2 ^ L := by
    simp [BitString]
  rw [hcard, htot]
  have hle : S.card ≤ L := by simpa using Finset.card_le_univ S
  have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - S.card) * (2 : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  push_cast
  rw [hpow, one_div, inv_pow]
  field_simp

private def itemBitBlock {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (j : Fin n) : Finset (Fin L) :=
  Finset.univ.image fun b : Fin h ↦ ⟨j.val * h + b.val, by
    have hj : j.val + 1 ≤ n := j.isLt
    have h1 : (j.val + 1) * h ≤ n * h := Nat.mul_le_mul_right h hj
    have hb : b.val < h := b.isLt
    have h2 : j.val * h + b.val < (j.val + 1) * h := by rw [Nat.add_mul, one_mul]; omega
    omega⟩

private theorem card_itemBitBlock {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (j : Fin n) :
    (itemBitBlock n h hnh j).card = h := by
  dsimp only [itemBitBlock]
  rw [Finset.card_image_of_injective _ (fun b₁ b₂ heq ↦ by
    have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)),
    Finset.card_univ, Fintype.card_fin]

private theorem disjoint_itemBitBlock {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) :
    Disjoint (itemBitBlock n h hnh j₁) (itemBitBlock n h hnh j₂) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 ↦ ?_
  obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨b₂, -, heq⟩ := Finset.mem_image.mp h2
  have hv := congrArg Fin.val heq; dsimp only at hv
  have h1lt := b₁.isLt
  have h2lt := b₂.isLt
  have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · have : (j₁.val + 1) * h ≤ j₂.val * h := Nat.mul_le_mul_right h hlt
    rw [Nat.add_mul, one_mul] at this; omega
  · have : (j₂.val + 1) * h ≤ j₁.val * h := Nat.mul_le_mul_right h hgt
    rw [Nat.add_mul, one_mul] at this; omega

theorem dens_bitSubsample_mem {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (j : Fin n) :
    (dens (Finset.univ.filter fun y : BitString L ↦ j ∈ bitSubsampleSet n h hnh y) : ℝ) =
      (1 / 2 : ℝ) ^ h := by
  have heq : (Finset.univ.filter fun y : BitString L ↦ j ∈ bitSubsampleSet n h hnh y) =
      Finset.univ.filter fun y : BitString L ↦ ∀ t ∈ itemBitBlock n h hnh j, y t = true := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bitSubsampleSet_iff,
      itemBitBlock, Finset.mem_image]
    exact ⟨fun H t ⟨b, ht⟩ ↦ ht ▸ H b, fun H b ↦ H _ ⟨b, rfl⟩⟩
  rw [heq, dens_bitString_allTrue, card_itemBitBlock]

theorem dens_bitSubsample_pair {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) {j₁ j₂ : Fin n}
    (hne : j₁ ≠ j₂) :
    (dens (Finset.univ.filter fun y : BitString L ↦
        j₁ ∈ bitSubsampleSet n h hnh y ∧ j₂ ∈ bitSubsampleSet n h hnh y) : ℝ) =
      (1 / 2 : ℝ) ^ (2 * h) := by
  have heq : (Finset.univ.filter fun y : BitString L ↦
        j₁ ∈ bitSubsampleSet n h hnh y ∧ j₂ ∈ bitSubsampleSet n h hnh y) =
      Finset.univ.filter fun y : BitString L ↦
        ∀ t ∈ itemBitBlock n h hnh j₁ ∪ itemBitBlock n h hnh j₂, y t = true := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bitSubsampleSet_iff,
      Finset.mem_union, itemBitBlock, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩ t (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩)
      · exact h1 b
      · exact h2 b
    · intro hall
      exact ⟨fun b ↦ hall _ (Or.inl ⟨b, rfl⟩), fun b ↦ hall _ (Or.inr ⟨b, rfl⟩)⟩
  rw [heq, dens_bitString_allTrue,
    Finset.card_union_of_disjoint (disjoint_itemBitBlock n h hnh hne),
    card_itemBitBlock, card_itemBitBlock, two_mul]

/-- Union-bound upper density for hitting `A : Finset (Fin n)` under uniform bit subsampling. -/
theorem dens_bitSubsample_hit_le {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L) (A : Finset (Fin n)) :
    (dens (Finset.univ.filter fun y : BitString L ↦
        ∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y) : ℝ) ≤
      (A.card : ℝ) * (1 / 2 : ℝ) ^ h := by
  have hsub : (Finset.univ.filter fun y : BitString L ↦
        ∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y) ⊆
      A.biUnion fun j ↦ Finset.univ.filter fun y : BitString L ↦ j ∈ bitSubsampleSet n h hnh y := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hy ⊢
    exact hy
  calc
    (dens (Finset.univ.filter fun y : BitString L ↦
        ∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y) : ℝ)
        ≤ (dens (A.biUnion fun j ↦
            Finset.univ.filter fun y : BitString L ↦ j ∈ bitSubsampleSet n h hnh y) : ℝ) :=
          NNRat.cast_le.mpr (Finset.dens_mono hsub)
    _ ≤ ∑ j ∈ A, (dens (Finset.univ.filter fun y : BitString L ↦
          j ∈ bitSubsampleSet n h hnh y) : ℝ) := by
          simp only [Finset.nnratCast_dens]
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_biUnion_le
    _ = ∑ _j ∈ A, (1 / 2 : ℝ) ^ h := Finset.sum_congr rfl fun j _ ↦ dens_bitSubsample_mem n h hnh j
    _ = (A.card : ℝ) * (1 / 2 : ℝ) ^ h := by simp [Finset.sum_const]

/-- Lower density for the good isolated-hit event under uniform bit subsampling:
`B_hi ∩ S y = ∅`, `(B_safe ∩ S y).card = 1`, and
`∑ j ∈ (S y).filter (· ∉ B_hi ∪ B_safe), w j ≤ W_max`. -/
theorem dens_bitSubsample_good_ge {L : ℕ} (n h : ℕ) (hnh : n * h ≤ L)
    (B_safe B_hi : Finset (Fin n)) (hdisj : Disjoint B_safe B_hi)
    (w : Fin n → ℕ) {W_max : ℕ} (hW : 1 ≤ W_max) {δ : ℝ}
    (h_hi : (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ h ≤ δ)
    (h_dup : (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ h ≤ δ)
    (h_lo : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (w j : ℝ)) * (1 / 2 : ℝ) ^ h ≤
      δ * (W_max : ℝ)) :
    (1 - 3 * δ) * (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ h ≤
      (dens (Finset.univ.filter fun y : BitString L ↦
        (∀ j ∈ B_hi, j ∉ bitSubsampleSet n h hnh y) ∧
        (B_safe.filter fun j ↦ j ∈ bitSubsampleSet n h hnh y).card = 1 ∧
        (∑ j ∈ (bitSubsampleSet n h hnh y).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
          W_max) : ℝ) := by
  classical
  let E_j (j : Fin n) : Finset (BitString L) := Finset.univ.filter fun y ↦
    j ∈ bitSubsampleSet n h hnh y ∧
    (∀ j' ∈ B_hi, j' ∉ bitSubsampleSet n h hnh y) ∧
    (∀ j' ∈ B_safe.erase j, j' ∉ bitSubsampleSet n h hnh y) ∧
    (∑ j' ∈ (bitSubsampleSet n h hnh y).filter (fun j' ↦ j' ∉ B_hi ∧ j' ∉ B_safe), w j') ≤ W_max
  have hE_disj : Set.PairwiseDisjoint (↑B_safe : Set (Fin n)) E_j := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine Finset.disjoint_left.mpr fun y h1 h2 ↦ ?_
    simp only [E_j, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2.2.1 j₂ (Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩) h2.1
  have hE_sub : B_safe.biUnion E_j ⊆
      Finset.univ.filter fun y : BitString L ↦
        (∀ j ∈ B_hi, j ∉ bitSubsampleSet n h hnh y) ∧
        (B_safe.filter fun j ↦ j ∈ bitSubsampleSet n h hnh y).card = 1 ∧
        (∑ j ∈ (bitSubsampleSet n h hnh y).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
          W_max := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    simp only [E_j, Finset.mem_filter, Finset.mem_univ, true_and] at hyj ⊢
    refine ⟨hyj.2.1, ?_, hyj.2.2.2⟩
    have hfilt : (B_safe.filter fun j' ↦ j' ∈ bitSubsampleSet n h hnh y) = {j} := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hj'B, hj'S⟩
        by_contra hne
        exact hyj.2.2.1 j' (Finset.mem_erase.mpr ⟨hne, hj'B⟩) hj'S
      · rintro rfl; exact ⟨hj, hyj.1⟩
    rw [hfilt, Finset.card_singleton]
  -- Lower bound each `dens (E_j j)` by `(1 - 3 * δ) * (1 / 2) ^ h`.
  have heach : ∀ j ∈ B_safe, (1 - 3 * δ) * (1 / 2 : ℝ) ^ h ≤ (dens (E_j j) : ℝ) := by
    intro j hj
    let All_j : Finset (BitString L) := Finset.univ.filter fun y ↦ j ∈ bitSubsampleSet n h hnh y
    let Bad1 : Finset (BitString L) :=
      B_hi.biUnion fun j' ↦ Finset.univ.filter fun y ↦
        j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y
    let Bad2 : Finset (BitString L) :=
      (B_safe.erase j).biUnion fun j' ↦ Finset.univ.filter fun y ↦
        j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y
    let Bad3 : Finset (BitString L) := Finset.univ.filter fun y ↦
      j ∈ bitSubsampleSet n h hnh y ∧
      W_max < ∑ j' ∈ (bitSubsampleSet n h hnh y).filter (fun j' ↦ j' ∉ B_hi ∧ j' ∉ B_safe), w j'
    have hcover : All_j ⊆ E_j j ∪ Bad1 ∪ Bad2 ∪ Bad3 := by
      intro y hy
      have hjy : j ∈ bitSubsampleSet n h hnh y := (Finset.mem_filter.mp hy).2
      by_cases h1 : ∀ j' ∈ B_hi, j' ∉ bitSubsampleSet n h hnh y
      · by_cases h2 : ∀ j' ∈ B_safe.erase j, j' ∉ bitSubsampleSet n h hnh y
        · by_cases h3 :
            ∑ j' ∈ (bitSubsampleSet n h hnh y).filter (fun j' ↦ j' ∉ B_hi ∧ j' ∉ B_safe), w j' ≤
              W_max
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy, h1, h2, h3⟩)))
          · push Not at h3
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy, h3⟩)
        · push Not at h2
          obtain ⟨j', hj'B, hj'S⟩ := h2
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr
              ⟨j', hj'B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy, hj'S⟩⟩))
      · push Not at h1
        obtain ⟨j', hj'B, hj'S⟩ := h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr
            ⟨j', hj'B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjy, hj'S⟩⟩)))
    have hdens_cover : (dens All_j : ℝ) ≤
        (dens (E_j j) : ℝ) + (dens Bad1 : ℝ) + (dens Bad2 : ℝ) + (dens Bad3 : ℝ) := by
      have hcard : All_j.card ≤ (E_j j).card + Bad1.card + Bad2.card + Bad3.card := by
        calc
          All_j.card ≤ (E_j j ∪ Bad1 ∪ Bad2 ∪ Bad3).card := Finset.card_le_card hcover
          _ ≤ (E_j j ∪ Bad1 ∪ Bad2).card + Bad3.card := Finset.card_union_le _ _
          _ ≤ (E_j j ∪ Bad1).card + Bad2.card + Bad3.card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (E_j j).card + Bad1.card + Bad2.card + Bad3.card :=
                Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      simp only [Finset.nnratCast_dens]
      rw [← add_div, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast hcard
    have hBad1 : (dens Bad1 : ℝ) ≤ δ * (1 / 2 : ℝ) ^ h := by
      have hsum : (dens Bad1 : ℝ) ≤ ∑ j' ∈ B_hi, (dens (Finset.univ.filter fun y : BitString L ↦
          j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y) : ℝ) := by
        simp only [Finset.nnratCast_dens, Bad1]
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Finset.card_biUnion_le
      have heval : ∑ j' ∈ B_hi, (dens (Finset.univ.filter fun y : BitString L ↦
          j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y) : ℝ) =
          (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ (2 * h) := by
        have hcong := Finset.sum_congr rfl fun j' hj' ↦
          dens_bitSubsample_pair n h hnh (show j ≠ j' from fun heq ↦
            Finset.disjoint_left.mp hdisj hj (heq ▸ hj'))
        rw [hcong, Finset.sum_const, nsmul_eq_mul]
      rw [heval, two_mul, pow_add] at hsum
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h]
    have hBad2 : (dens Bad2 : ℝ) ≤ δ * (1 / 2 : ℝ) ^ h := by
      have hsum : (dens Bad2 : ℝ) ≤ ∑ j' ∈ B_safe.erase j,
          (dens (Finset.univ.filter fun y : BitString L ↦
            j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y) : ℝ) := by
        simp only [Finset.nnratCast_dens, Bad2]
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact_mod_cast Finset.card_biUnion_le
      have heval : ∑ j' ∈ B_safe.erase j,
          (dens (Finset.univ.filter fun y : BitString L ↦
            j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y) : ℝ) =
          ((B_safe.erase j).card : ℝ) * (1 / 2 : ℝ) ^ (2 * h) := by
        have hcong : ∑ j' ∈ B_safe.erase j,
            (dens (Finset.univ.filter fun y : BitString L ↦
              j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y) : ℝ) =
            ∑ _j' ∈ B_safe.erase j, (1 / 2 : ℝ) ^ (2 * h) :=
          Finset.sum_congr rfl fun j' hj' ↦
            dens_bitSubsample_pair n h hnh (Finset.mem_erase.mp hj').1.symm
        rw [hcong, Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((B_safe.erase j).card : ℝ) ≤ (B_safe.card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      rw [heval, two_mul, pow_add] at hsum
      have h1 : ((B_safe.erase j).card : ℝ) * (1 / 2 : ℝ) ^ h ≤ δ :=
        (mul_le_mul_of_nonneg_right hcard_le (by positivity)).trans h_dup
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h]
    have hBad3 : (dens Bad3 : ℝ) ≤ δ * (1 / 2 : ℝ) ^ h := by
      let Lo : Finset (Fin n) := Finset.univ.filter fun j' ↦ j' ∉ B_hi ∧ j' ∉ B_safe
      have hmarkov : (Bad3.card : ℝ) * (W_max : ℝ) ≤
          ∑ y : BitString L, if j ∈ bitSubsampleSet n h hnh y then
            ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0
          else 0 := by
        calc
          (Bad3.card : ℝ) * (W_max : ℝ) = ∑ _y ∈ Bad3, (W_max : ℝ) := by simp [Finset.sum_const]
          _ ≤ ∑ y ∈ Bad3, ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0 := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                have hy' := (Finset.mem_filter.mp hy).2.2
                have hfilt_eq :
                    (bitSubsampleSet n h hnh y).filter (fun j' ↦ j' ∉ B_hi ∧ j' ∉ B_safe) =
                    Lo.filter (fun j' ↦ j' ∈ bitSubsampleSet n h hnh y) := by
                  ext j'; simp [Lo, and_comm]
                rw [hfilt_eq] at hy'
                rw [← Finset.sum_filter]
                have hle : (W_max : ℝ) ≤
                    (((Lo.filter fun j' ↦ j' ∈ bitSubsampleSet n h hnh y).sum w : ℕ) : ℝ) := by
                  exact_mod_cast hy'.le
                simpa [Nat.cast_sum] using hle
          _ = ∑ y ∈ Bad3, if j ∈ bitSubsampleSet n h hnh y then
                ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0
              else 0 := Finset.sum_congr rfl fun y hy ↦ by
                simp only [(Finset.mem_filter.mp hy).2.1, ↓reduceIte]
          _ ≤ ∑ y : BitString L, if j ∈ bitSubsampleSet n h hnh y then
                ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0
              else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
                  split_ifs
                  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
                  · exact le_rfl
      have hswap : (∑ y : BitString L, if j ∈ bitSubsampleSet n h hnh y then
            ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0
          else 0) =
          ∑ j' ∈ Lo, (w j' : ℝ) *
            ((Finset.univ.filter fun y : BitString L ↦
              j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y).card : ℝ) := by
        have hrew : ∀ y : BitString L,
            (if j ∈ bitSubsampleSet n h hnh y then
              ∑ j' ∈ Lo, if j' ∈ bitSubsampleSet n h hnh y then (w j' : ℝ) else 0
            else 0) =
            ∑ j' ∈ Lo, if j ∈ bitSubsampleSet n h hnh y ∧ j' ∈ bitSubsampleSet n h hnh y then
              (w j' : ℝ) else 0 := by
          intro y
          by_cases hjy : j ∈ bitSubsampleSet n h hnh y
          · simp [hjy]
          · simp [hjy]
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have htot_pos : (0 : ℝ) < (Fintype.card (BitString L) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hW_pos : (0 : ℝ) < (W_max : ℝ) := Nat.cast_pos.mpr hW
      have hdens_markov : (dens Bad3 : ℝ) * (W_max : ℝ) ≤
          (∑ j' ∈ Lo, (w j' : ℝ)) * (1 / 2 : ℝ) ^ (2 * h) := by
        rw [Finset.nnratCast_dens, div_mul_eq_mul_div, div_le_iff₀ htot_pos]
        rw [hswap] at hmarkov
        refine hmarkov.trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun j' hj' ↦ ?_
        have hne : j ≠ j' := fun heq ↦ (Finset.mem_filter.mp hj').2.2 (heq ▸ hj)
        have hpair := dens_bitSubsample_pair n h hnh hne
        rw [Finset.nnratCast_dens, div_eq_iff htot_pos.ne'] at hpair
        rw [hpair, mul_assoc]
      have hLo_sub : Lo ⊆ Finset.univ.filter fun j' ↦ j' ∉ B_hi := fun j' hj' ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj').2.1⟩
      have hLo_le : ∑ j' ∈ Lo, (w j' : ℝ) ≤
          ∑ j' ∈ Finset.univ.filter (fun j' ↦ j' ∉ B_hi), (w j' : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hLo_sub fun _ _ _ ↦ Nat.cast_nonneg _
      rw [two_mul, pow_add] at hdens_markov
      have h1 : (dens Bad3 : ℝ) * (W_max : ℝ) ≤ (δ * (W_max : ℝ)) * (1 / 2 : ℝ) ^ h := by
        calc
          (dens Bad3 : ℝ) * (W_max : ℝ)
              ≤ (∑ j' ∈ Lo, (w j' : ℝ)) * ((1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) := hdens_markov
          _ ≤ (∑ j' ∈ Finset.univ.filter (fun j' ↦ j' ∉ B_hi), (w j' : ℝ)) *
                ((1 / 2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) := by gcongr
          _ = ((∑ j' ∈ Finset.univ.filter (fun j' ↦ j' ∉ B_hi), (w j' : ℝ)) *
                (1 / 2 : ℝ) ^ h) * (1 / 2 : ℝ) ^ h := by ring
          _ ≤ (δ * (W_max : ℝ)) * (1 / 2 : ℝ) ^ h := by gcongr
      nlinarith
    have hAll : (dens All_j : ℝ) = (1 / 2 : ℝ) ^ h := dens_bitSubsample_mem n h hnh j
    linarith
  have hsum_dens : (dens (B_safe.biUnion E_j) : ℝ) = ∑ j ∈ B_safe, (dens (E_j j) : ℝ) := by
    simp only [Finset.nnratCast_dens]
    rw [← Finset.sum_div, Finset.card_biUnion hE_disj, Nat.cast_sum]
  calc
    (1 - 3 * δ) * (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ h
        = ∑ _j ∈ B_safe, (1 - 3 * δ) * (1 / 2 : ℝ) ^ h := by
          simp [Finset.sum_const]; ring
    _ ≤ ∑ j ∈ B_safe, (dens (E_j j) : ℝ) := Finset.sum_le_sum heach
    _ = (dens (B_safe.biUnion E_j) : ℝ) := hsum_dens.symm
    _ ≤ _ := NNRat.cast_le.mpr (Finset.dens_mono hE_sub)

/-! ### Read-once branching programs for Nisan PRG derandomization (Appendix A) -/

/-- Width-`4` read-once branching program deciding `∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y`
(for `h ≥ 1`, `n * h ≤ L`). Reads the `n` disjoint `h`-bit blocks strictly once in order. -/
def upperSubsampleProgram {L : ℕ} (n h : ℕ) (_hh : 1 ≤ h) (_hnh : n * h ≤ L)
    (A : Finset (Fin n)) :
    ReadOnceProgram L (Bool × Bool) Bool where
  start := (false, true)
  step idx st a :=
    if hlt : idx.val < n * h then
      let j : Fin n := ⟨idx.val / h, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let cur := st.2 && a
      if idx.val % h = h - 1 then
        (st.1 || (cur && decide (j ∈ A)), true)
      else
        (st.1, cur)
    else st
  accept st := st.1

private theorem foldl_add_one {L : ℕ} {S : Type*} (f : Fin L → S → S) (s₀ : S)
    (a b : ℕ) (hab : a + (b + 1) ≤ L) :
    Fin.foldl (a + (b + 1)) (fun s (i : Fin (a + (b + 1))) ↦
        f ⟨i.val, lt_of_lt_of_le i.isLt hab⟩ s) s₀ =
      f ⟨a + b, by omega⟩
        (Fin.foldl (a + b) (fun s (i : Fin (a + b)) ↦
          f ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ s) s₀) := by
  have h1 := Fin.foldl_succ_last (n := a + b)
    (fun s (i : Fin (a + b + 1)) ↦ f ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩ s) s₀
  simpa [Nat.add_assoc] using h1

private theorem foldl_prefix_eq {L : ℕ} {S : Type*} (f : Fin L → S → S) (s₀ : S)
    {M : ℕ} (hM : M ≤ L) (hnoop : ∀ i : Fin L, M ≤ i.val → ∀ s, f i s = s) :
    Fin.foldl L (fun s i ↦ f i s) s₀ =
      Fin.foldl M (fun s i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ s) s₀ := by
  have hgen : ∀ k (hk : k ≤ L), M ≤ k →
      Fin.foldl k (fun s i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ s) s₀ =
      Fin.foldl M (fun s i ↦ f ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ s) s₀ := by
    intro k
    induction k with
    | zero =>
      intro hk hMk
      have : M = 0 := by omega
      subst this; rfl
    | succ k ih =>
      intro hk hMk
      by_cases hEq : M = k + 1
      · subst hEq; rfl
      · rw [Fin.foldl_succ_last]
        have hMk' : M ≤ (⟨k, hk⟩ : Fin L).val := by dsimp; omega
        have hstep : f ⟨k, hk⟩ (Fin.foldl k (fun s (i : Fin k) ↦
            f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ s) s₀) =
            Fin.foldl k (fun s (i : Fin k) ↦
              f ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ s) s₀ :=
          hnoop ⟨k, hk⟩ hMk' _
        simpa [Fin.castSucc] using hstep.trans (ih (Nat.le_of_succ_le hk) (by omega))
  simpa using hgen L le_rfl hM

private theorem eval_upperSubsampleProgram {L : ℕ} (n h : ℕ) (hh : 1 ≤ h) (hnh : n * h ≤ L)
    (A : Finset (Fin n)) (y : BitString L) :
    (upperSubsampleProgram n h hh hnh A).eval y =
      decide (∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y) := by
  set P := upperSubsampleProgram n h hh hnh A
  have hpref := foldl_prefix_eq (fun i s ↦ P.step i s (y i)) P.start hnh (fun i hi s ↦ by
    simp [P, upperSubsampleProgram, Nat.not_lt.mpr hi])
  -- Track state after `k` items (`k * h` bits): `(decide (∃ j < k, j ∈ A ∧ j ∈ S y), true)`.
  have hind : ∀ k (hk : k ≤ n),
      Fin.foldl (k * h) (fun s (i : Fin (k * h)) ↦
        P.step ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.mul_le_mul_right h hk).trans hnh)⟩ s
          (y ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.mul_le_mul_right h hk).trans hnh)⟩)) P.start =
      (decide (∃ j : Fin n, j.val < k ∧ j ∈ A ∧ j ∈ bitSubsampleSet n h hnh y), true) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [P, upperSubsampleProgram]
    | succ k ih =>
      intro hk
      set j₀ : Fin n := ⟨k, hk⟩
      -- Inner induction over `r ≤ h` bits of item `k`.
      have hinner : ∀ r (hr : r ≤ h),
          Fin.foldl (k * h + r) (fun s (i : Fin (k * h + r)) ↦
            P.step ⟨i.val, lt_of_lt_of_le i.isLt (by
              have : k * h + r ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
              exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))⟩ s
              (y ⟨i.val, lt_of_lt_of_le i.isLt (by
                have : k * h + r ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))⟩)) P.start =
          if r = h then
            (decide (∃ j : Fin n, j.val < k + 1 ∧ j ∈ A ∧ j ∈ bitSubsampleSet n h hnh y), true)
          else
            (decide (∃ j : Fin n, j.val < k ∧ j ∈ A ∧ j ∈ bitSubsampleSet n h hnh y),
              decide (∀ b : Fin h, b.val < r → y ⟨k * h + b.val, by
                have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                omega⟩ = true)) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hne : 0 ≠ h := by omega
          simp only [Nat.add_zero, hne, ↓reduceIte]
          simpa using ih (Nat.le_of_succ_le hk)
        | succ r ihr =>
          intro hr
          have hr_lt : r < h := by omega
          rw [foldl_add_one (fun i s ↦ P.step i s (y i)) P.start (k * h) r (by
            have : k * h + (r + 1) ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
            exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))]
          have hprev := ihr (Nat.le_of_succ_le hr)
          have hne_r : r ≠ h := by omega
          simp only [hne_r, ↓reduceIte] at hprev
          rw [hprev]
          have hlt_nh : k * h + r < n * h := by
            have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
            rw [Nat.add_mul, one_mul] at h1; omega
          have hdiv : (k * h + r) / h = k := by
            rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
          have hmod : (k * h + r) % h = r := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          simp only [P, upperSubsampleProgram, hlt_nh, ↓reduceDIte, hmod]
          have hcur : (decide (∀ b : Fin h, b.val < r →
              y ⟨k * h + b.val, by
                have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                omega⟩ = true) && y ⟨k * h + r, lt_of_lt_of_le hlt_nh hnh⟩) =
              decide (∀ b : Fin h, b.val < r + 1 →
                y ⟨k * h + b.val, by
                  have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                  have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                  omega⟩ = true) := by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hall, hr_t⟩ b hb
              by_cases hbr : b.val < r
              · exact hall b hbr
              · have hbe : b.val = r := by omega
                simpa [hbe] using hr_t
            · intro hall
              exact ⟨fun b hb ↦ hall b (by omega), hall ⟨r, hr_lt⟩ (by dsimp; omega)⟩
          rw [hcur]
          by_cases hlast : r + 1 = h
          · have hmod_iff : (r = h - 1) ↔ True := iff_true_intro (by omega)
            simp only [hlast, hmod_iff, ↓reduceIte]
            congr 1
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            have hmem_j0 : (∀ b : Fin h, b.val < h → y ⟨k * h + b.val, by
                have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                omega⟩ = true) ↔
                j₀ ∈ bitSubsampleSet n h hnh y := by
              rw [mem_bitSubsampleSet_iff]
              exact ⟨fun H b ↦ H b b.isLt, fun H b _ ↦ H b⟩
            have hj_eq : (⟨(k * h + r) / h,
                Nat.div_lt_of_lt_mul (mul_comm n h ▸ hlt_nh)⟩ : Fin n) = j₀ :=
              Fin.ext hdiv
            simp only [hmem_j0, hj_eq]
            constructor
            · rintro (⟨j, hjlt, hjA, hjS⟩ | ⟨hjS, hjA⟩)
              · exact ⟨j, by omega, hjA, hjS⟩
              · exact ⟨j₀, by simp [j₀], hjA, hjS⟩
            · rintro ⟨j, hjlt, hjA, hjS⟩
              by_cases hjk : j.val < k
              · exact Or.inl ⟨j, hjk, hjA, hjS⟩
              · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                exact Or.inr ⟨hjeq ▸ hjS, hjeq ▸ hjA⟩
          · have hmod_ne : r ≠ h - 1 := by omega
            simp only [hlast, hmod_ne, ↓reduceIte]
      have hdone := hinner h le_rfl
      simp only [↓reduceIte] at hdone
      simpa [Nat.add_mul, one_mul] using hdone
  have hfinal := hind n le_rfl
  change (P.finalState y).1 = _
  rw [ReadOnceProgram.finalState, hpref, hfinal]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨j, _, hjA, hjS⟩ ↦ ⟨j, hjA, hjS⟩, fun ⟨j, hjA, hjS⟩ ↦ ⟨j, j.isLt, hjA, hjS⟩⟩

/-- Width-`12 * (W_max + 2)` read-once branching program deciding the good isolated-hit event of
`dens_bitSubsample_good_ge` for `h ≥ 1`, `n * h ≤ L`. -/
def lowerSubsampleProgram {L : ℕ} (n h : ℕ) (_hh : 1 ≤ h) (_hnh : n * h ≤ L)
    (B_safe B_hi : Finset (Fin n)) (w : Fin n → ℕ) (W_max : ℕ) :
    ReadOnceProgram L (Bool × Fin 3 × Fin (W_max + 2) × Bool) Bool where
  start := (false, ⟨0, by omega⟩, ⟨0, by omega⟩, true)
  step idx st a :=
    if hlt : idx.val < n * h then
      let j : Fin n := ⟨idx.val / h, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let cur := st.2.2.2 && a
      if idx.val % h = h - 1 then
        if cur then
          let hitHi' := st.1 || decide (j ∈ B_hi)
          let cntSafe' : Fin 3 :=
            if j ∈ B_safe then ⟨min (st.2.1.val + 1) 2, by omega⟩ else st.2.1
          let sumLo' : Fin (W_max + 2) :=
            if j ∉ B_hi ∧ j ∉ B_safe then
              ⟨min (st.2.2.1.val + w j) (W_max + 1), by omega⟩
            else st.2.2.1
          (hitHi', cntSafe', sumLo', true)
        else
          (st.1, st.2.1, st.2.2.1, true)
      else
        (st.1, st.2.1, st.2.2.1, cur)
    else st
  accept st := !st.1 && decide (st.2.1.val = 1) && decide (st.2.2.1.val ≤ W_max)

private theorem eval_lowerSubsampleProgram {L : ℕ} (n h : ℕ) (hh : 1 ≤ h) (hnh : n * h ≤ L)
    (B_safe B_hi : Finset (Fin n)) (w : Fin n → ℕ) (W_max : ℕ) (y : BitString L) :
    (lowerSubsampleProgram n h hh hnh B_safe B_hi w W_max).eval y =
      decide ((∀ j ∈ B_hi, j ∉ bitSubsampleSet n h hnh y) ∧
        (B_safe.filter fun j ↦ j ∈ bitSubsampleSet n h hnh y).card = 1 ∧
        (∑ j ∈ (bitSubsampleSet n h hnh y).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
          W_max) := by
  set P := lowerSubsampleProgram n h hh hnh B_safe B_hi w W_max
  have hpref := foldl_prefix_eq (fun i s ↦ P.step i s (y i)) P.start hnh (fun i hi s ↦ by
    simp [P, lowerSubsampleProgram, Nat.not_lt.mpr hi])
  let prefState (k : ℕ) : Bool × Fin 3 × Fin (W_max + 2) × Bool :=
    (decide (∃ j : Fin n, j.val < k ∧ j ∈ B_hi ∧ j ∈ bitSubsampleSet n h hnh y),
     ⟨min ((B_safe.filter fun j ↦ j.val < k ∧ j ∈ bitSubsampleSet n h hnh y).card) 2, by omega⟩,
     ⟨min (∑ j ∈ (bitSubsampleSet n h hnh y).filter (fun j ↦ j.val < k ∧ j ∉ B_hi ∧ j ∉ B_safe),
        w j) (W_max + 1), by omega⟩,
     true)
  have hind : ∀ k (hk : k ≤ n),
      Fin.foldl (k * h) (fun s (i : Fin (k * h)) ↦
        P.step ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.mul_le_mul_right h hk).trans hnh)⟩ s
          (y ⟨i.val, lt_of_lt_of_le i.isLt ((Nat.mul_le_mul_right h hk).trans hnh)⟩)) P.start =
      prefState k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [P, lowerSubsampleProgram, prefState]
    | succ k ih =>
      intro hk
      set j₀ : Fin n := ⟨k, hk⟩
      have hinner : ∀ r (hr : r ≤ h),
          Fin.foldl (k * h + r) (fun s (i : Fin (k * h + r)) ↦
            P.step ⟨i.val, lt_of_lt_of_le i.isLt (by
              have : k * h + r ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
              exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))⟩ s
              (y ⟨i.val, lt_of_lt_of_le i.isLt (by
                have : k * h + r ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))⟩)) P.start =
          if r = h then prefState (k + 1)
          else ((prefState k).1, (prefState k).2.1, (prefState k).2.2.1,
            decide (∀ b : Fin h, b.val < r → y ⟨k * h + b.val, by
              have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
              have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
              omega⟩ = true)) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hne : 0 ≠ h := by omega
          simp only [Nat.add_zero, hne, ↓reduceIte]
          have hih := ih (Nat.le_of_succ_le hk)
          simpa [prefState] using hih
        | succ r ihr =>
          intro hr
          have hr_lt : r < h := by omega
          rw [foldl_add_one (fun i s ↦ P.step i s (y i)) P.start (k * h) r (by
            have : k * h + (r + 1) ≤ (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
            exact this.trans ((Nat.mul_le_mul_right h hk).trans hnh))]
          have hprev := ihr (Nat.le_of_succ_le hr)
          have hne_r : r ≠ h := by omega
          simp only [hne_r, ↓reduceIte] at hprev
          rw [hprev]
          have hlt_nh : k * h + r < n * h := by
            have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
            rw [Nat.add_mul, one_mul] at h1; omega
          have hdiv : (k * h + r) / h = k := by
            rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr_lt, zero_add]
          have hmod : (k * h + r) % h = r := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
          simp only [P, lowerSubsampleProgram, hlt_nh, ↓reduceDIte, hmod]
          have hcur : (decide (∀ b : Fin h, b.val < r →
              y ⟨k * h + b.val, by
                have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                omega⟩ = true) && y ⟨k * h + r, lt_of_lt_of_le hlt_nh hnh⟩) =
              decide (∀ b : Fin h, b.val < r + 1 →
                y ⟨k * h + b.val, by
                  have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                  have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                  omega⟩ = true) := by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hall, hr_t⟩ b hb
              by_cases hbr : b.val < r
              · exact hall b hbr
              · have hbe : b.val = r := by omega
                simpa [hbe] using hr_t
            · intro hall
              exact ⟨fun b hb ↦ hall b (by omega), hall ⟨r, hr_lt⟩ (by dsimp; omega)⟩
          rw [hcur]
          by_cases hlast : r + 1 = h
          · have hmod_iff : (r = h - 1) ↔ True := iff_true_intro (by omega)
            simp only [hlast, hmod_iff, ↓reduceIte]
            have hmem_j0 : decide (∀ b : Fin h, b.val < h → y ⟨k * h + b.val, by
                have h1 : (k + 1) * h ≤ n * h := Nat.mul_le_mul_right h hk
                have : k * h + b.val < (k + 1) * h := by rw [Nat.add_mul, one_mul]; omega
                omega⟩ = true) =
                decide (j₀ ∈ bitSubsampleSet n h hnh y) := by
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq, mem_bitSubsampleSet_iff]
              exact ⟨fun H b ↦ H b b.isLt, fun H b _ ↦ H b⟩
            have hj_eq : (⟨(k * h + r) / h,
                Nat.div_lt_of_lt_mul (mul_comm n h ▸ hlt_nh)⟩ : Fin n) = j₀ :=
              Fin.ext hdiv
            simp only [hmem_j0, hj_eq]
            have hfilt_safe :
                (B_safe.filter fun j ↦ j.val < k + 1 ∧ j ∈ bitSubsampleSet n h hnh y) =
                if j₀ ∈ bitSubsampleSet n h hnh y ∧ j₀ ∈ B_safe then
                  insert j₀ (B_safe.filter fun j ↦ j.val < k ∧ j ∈ bitSubsampleSet n h hnh y)
                else B_safe.filter fun j ↦ j.val < k ∧ j ∈ bitSubsampleSet n h hnh y := by
              split_ifs with hcond
              · ext j
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hjB, hjlt, hjS⟩
                  by_cases hjk : j.val < k
                  · exact Or.inr ⟨hjB, hjk, hjS⟩
                  · exact Or.inl (Fin.ext (by dsimp [j₀]; omega))
                · rintro (rfl | ⟨hjB, hjk, hjS⟩)
                  · exact ⟨hcond.2, by simp [j₀], hcond.1⟩
                  · exact ⟨hjB, by omega, hjS⟩
              · ext j
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hjB, hjlt, hjS⟩
                  refine ⟨hjB, ?_, hjS⟩
                  by_contra hge
                  have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                  exact hcond ⟨hjeq ▸ hjS, hjeq ▸ hjB⟩
                · rintro ⟨hjB, hjk, hjS⟩; exact ⟨hjB, by omega, hjS⟩
            have hfilt_lo :
                ((bitSubsampleSet n h hnh y).filter fun j ↦ j.val < k + 1 ∧ j ∉ B_hi ∧ j ∉ B_safe) =
                if j₀ ∈ bitSubsampleSet n h hnh y ∧ j₀ ∉ B_hi ∧ j₀ ∉ B_safe then
                  insert j₀ ((bitSubsampleSet n h hnh y).filter fun j ↦
                    j.val < k ∧ j ∉ B_hi ∧ j ∉ B_safe)
                else (bitSubsampleSet n h hnh y).filter fun j ↦
                  j.val < k ∧ j ∉ B_hi ∧ j ∉ B_safe := by
              split_ifs with hcond
              · ext j
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨hjS, hjlt, hjH, hjB⟩
                  by_cases hjk : j.val < k
                  · exact Or.inr ⟨hjS, hjk, hjH, hjB⟩
                  · exact Or.inl (Fin.ext (by dsimp [j₀]; omega))
                · rintro (rfl | ⟨hjS, hjk, hjH, hjB⟩)
                  · exact ⟨hcond.1, by simp [j₀], hcond.2.1, hcond.2.2⟩
                  · exact ⟨hjS, by omega, hjH, hjB⟩
              · ext j
                simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hjS, hjlt, hjH, hjB⟩
                  refine ⟨hjS, ?_, hjH, hjB⟩
                  by_contra hge
                  have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                  exact hcond ⟨hjeq ▸ hjS, hjeq ▸ hjH, hjeq ▸ hjB⟩
                · rintro ⟨hjS, hjk, hjH, hjB⟩; exact ⟨hjS, by omega, hjH, hjB⟩
            have hj0_not_safe :
                j₀ ∉ B_safe.filter fun j ↦ j.val < k ∧ j ∈ bitSubsampleSet n h hnh y := by
              simp [j₀]
            have hj0_not_lo :
                j₀ ∉ (bitSubsampleSet n h hnh y).filter fun j ↦
                  j.val < k ∧ j ∉ B_hi ∧ j ∉ B_safe := by
              simp [j₀]
            by_cases hjS : j₀ ∈ bitSubsampleSet n h hnh y
            · simp only [hjS, decide_true, ↓reduceIte, prefState]
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
              · apply Bool.eq_iff_iff.mpr
                simp only [Bool.or_eq_true, decide_eq_true_eq]
                constructor
                · rintro (⟨j, hjk, hjH, hjSy⟩ | hjH)
                  · exact ⟨j, by omega, hjH, hjSy⟩
                  · exact ⟨j₀, by simp [j₀], hjH, hjS⟩
                · rintro ⟨j, hjlt, hjH, hjSy⟩
                  by_cases hjk : j.val < k
                  · exact Or.inl ⟨j, hjk, hjH, hjSy⟩
                  · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                    exact Or.inr (hjeq ▸ hjH)
              · apply Fin.ext
                by_cases hjB : j₀ ∈ B_safe
                · simp only [hjB, ↓reduceIte, hfilt_safe, hjS, and_self,
                    Finset.card_insert_of_notMem hj0_not_safe]
                  omega
                · simp only [hjB, ↓reduceIte, hfilt_safe, hjS, and_false]
              · apply Fin.ext
                by_cases hjLo : j₀ ∉ B_hi ∧ j₀ ∉ B_safe
                · simp only [hjLo.1, hjLo.2, not_false_eq_true, and_self, ↓reduceIte, hfilt_lo, hjS,
                    Finset.sum_insert hj0_not_lo]
                  omega
                · simp only [hjLo, ↓reduceIte, hfilt_lo, hjS, true_and]
            · simp only [hjS, decide_false, Bool.false_eq_true, ↓reduceIte, prefState]
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
              · apply Bool.eq_iff_iff.mpr
                simp only [decide_eq_true_eq]
                constructor
                · rintro ⟨j, hjk, hjH, hjSy⟩; exact ⟨j, by omega, hjH, hjSy⟩
                · rintro ⟨j, hjlt, hjH, hjSy⟩
                  refine ⟨j, ?_, hjH, hjSy⟩
                  by_contra hge
                  have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
                  exact hjS (hjeq ▸ hjSy)
              · apply Fin.ext
                simp only [hfilt_safe, hjS, false_and, ↓reduceIte]
              · apply Fin.ext
                simp only [hfilt_lo, hjS, false_and, ↓reduceIte]
          · have hmod_ne : r ≠ h - 1 := by omega
            simp only [hlast, hmod_ne, ↓reduceIte]
      have hdone := hinner h le_rfl
      simp only [↓reduceIte] at hdone
      simpa [Nat.add_mul, one_mul] using hdone
  have hfinal := hind n le_rfl
  change P.accept (P.finalState y) = _
  rw [ReadOnceProgram.finalState, hpref, hfinal]
  apply Bool.eq_iff_iff.mpr
  simp only [P, lowerSubsampleProgram, prefState, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, Fin.isLt, true_and]
  constructor
  · rintro ⟨⟨hnoHi, hcnt⟩, hsum⟩
    refine ⟨fun j hjB hjS ↦ hnoHi ⟨j, hjB, hjS⟩, by omega, by omega⟩
  · rintro ⟨hnoHi, hcnt, hsum⟩
    refine ⟨⟨?_, by omega⟩, by omega⟩
    rintro ⟨j, hjB, hjS⟩
    exact hnoHi j hjB hjS

private theorem abs_dens_eval_bitGenerator_le_inv_two_pow {S : Type*} [Fintype S]
    (k_prg a d : ℕ) (hcard : Fintype.card S ≤ 2 ^ a)
    (P : ReadOnceProgram (2 ^ k_prg * (2 * (k_prg + a + d))) S Bool) :
    |(dens (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          P.eval (bitGenerator (2 * (k_prg + a + d)) k_prg z) = true) : ℝ) -
        (dens (Finset.univ.filter fun y : BitString (2 ^ k_prg * (2 * (k_prg + a + d))) ↦
          P.eval y = true) : ℝ)| ≤ ((2 ^ d : ℕ) : ℝ)⁻¹ := by
  have habs := abs_dens_eval_bitGenerator_sub_le (2 * (k_prg + a + d)) k_prg P
  refine habs.trans ?_
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * (k_prg + a + d))) = (2 : ℝ) ^ (k_prg + a + d) := by
    rw [Nat.mul_comm, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hcard_r : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast hcard
  have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ (k_prg + a + d) := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ hden_pos]
  have hrhs : ((2 : ℝ) ^ d)⁻¹ * (2 * (2 : ℝ) ^ (k_prg + a + d)) =
      2 * (2 : ℝ) ^ k_prg * (2 : ℝ) ^ a := by
    rw [pow_add, pow_add]
    field_simp
  rw [hrhs]
  have h1 : ((2 : ℝ) ^ k_prg - 1) * (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ k_prg * (2 : ℝ) ^ a := by
    have hsub : (2 : ℝ) ^ k_prg - 1 ≤ (2 : ℝ) ^ k_prg := by linarith
    exact mul_le_mul hsub hcard_r (Nat.cast_nonneg _) (by positivity)
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k_prg * (2 : ℝ) ^ a := by positivity
  linarith

/-- **Appendix A Nisan upper-hit bound**: for any `A : Finset (Fin n)` and Nisan parameters
`(k_prg, a, d)` with `4 ≤ 2 ^ a` and `n * h ≤ 2 ^ k_prg * (2 * (k_prg + a + d))`,
the Nisan PRG hit probability is within `2 ^ (-d)` of the uniform upper bound `|A| * 2 ^ (-h)`. -/
theorem dens_nisanSubsample_hit_le {k_prg a d n h : ℕ} (ha : 4 ≤ 2 ^ a)
    (hnh : n * h ≤ 2 ^ k_prg * (2 * (k_prg + a + d))) (A : Finset (Fin n)) :
    (dens (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
        ∃ j ∈ A, j ∈ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z) : ℝ) ≤
      (A.card : ℝ) * (1 / 2 : ℝ) ^ h + ((2 ^ d : ℕ) : ℝ)⁻¹ := by
  by_cases hh0 : h = 0
  · subst hh0
    by_cases hA : A.Nonempty
    · have h1 : (dens (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          ∃ j ∈ A, j ∈ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n 0 hnh z) : ℝ) ≤ 1 := by
        rw [Finset.nnratCast_dens, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
        exact_mod_cast Finset.card_le_univ _
      have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA.card_pos
      have hnn : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹ := by positivity
      simp only [pow_zero, mul_one]
      linarith
    · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst hAe
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
        Finset.dens_empty, NNRat.cast_zero, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
      positivity
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    let P := upperSubsampleProgram n h hh hnh A
    have hcardP : Fintype.card (Bool × Bool) ≤ 2 ^ a := by
      simpa [Fintype.card_prod] using ha
    have habs := abs_dens_eval_bitGenerator_le_inv_two_pow k_prg a d hcardP P
    have hcard_eq1 :
        (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          ∃ j ∈ A, j ∈ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z) =
        Finset.univ.filter fun z ↦ P.eval (bitGenerator (2 * (k_prg + a + d)) k_prg z) = true := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, eval_upperSubsampleProgram,
        decide_eq_true_eq, nisanSubsampleSet_eq]
    have hcard_eq2 :
        (Finset.univ.filter fun y : BitString (2 ^ k_prg * (2 * (k_prg + a + d))) ↦
          ∃ j ∈ A, j ∈ bitSubsampleSet n h hnh y) =
        Finset.univ.filter fun y ↦ P.eval y = true := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, eval_upperSubsampleProgram,
        decide_eq_true_eq]
    rw [hcard_eq1]
    have huni := dens_bitSubsample_hit_le n h hnh A
    rw [hcard_eq2] at huni
    linarith [(abs_sub_le_iff.mp habs).1]

/-- **Appendix A Nisan isolated-hit lower bound**: for any disjoint `B_safe, B_hi`, weights `w`,
threshold `W_max ≥ 1`, and Nisan parameters `(k_prg, a, d)` with `12 * (W_max + 2) ≤ 2 ^ a` and
`n * h ≤ 2 ^ k_prg * (2 * (k_prg + a + d))`, the Nisan PRG good isolated-hit density is within
`2 ^ (-d)` of the uniform lower bound `(1 - 3 δ) * |B_safe| * 2 ^ (-h)`. -/
theorem dens_nisanSubsample_good_ge {k_prg a d n h : ℕ}
    (B_safe B_hi : Finset (Fin n)) (hdisj : Disjoint B_safe B_hi)
    (w : Fin n → ℕ) {W_max : ℕ} (hW : 1 ≤ W_max) (ha : 12 * (W_max + 2) ≤ 2 ^ a)
    (hnh : n * h ≤ 2 ^ k_prg * (2 * (k_prg + a + d))) {δ : ℝ}
    (h_hi : (B_hi.card : ℝ) * (1 / 2 : ℝ) ^ h ≤ δ)
    (h_dup : (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ h ≤ δ)
    (h_lo : (∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ B_hi), (w j : ℝ)) * (1 / 2 : ℝ) ^ h ≤
      δ * (W_max : ℝ)) :
    (1 - 3 * δ) * (B_safe.card : ℝ) * (1 / 2 : ℝ) ^ h - ((2 ^ d : ℕ) : ℝ)⁻¹ ≤
      (dens (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
        (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z) ∧
        (B_safe.filter fun j ↦ j ∈ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z).card =
          1 ∧
        (∑ j ∈ (nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z).filter
          (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max) : ℝ) := by
  by_cases hh0 : h = 0
  · subst hh0
    have hall : ∀ z : BitSeed (2 * (k_prg + a + d)) k_prg,
        nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n 0 hnh z = Finset.univ := by
      intro z; ext j; simp [nisanSubsampleSet_eq, mem_bitSubsampleSet_iff]
    have hall_u : ∀ y : BitString (2 ^ k_prg * (2 * (k_prg + a + d))),
        bitSubsampleSet n 0 hnh y = Finset.univ := by
      intro y; ext j; simp [mem_bitSubsampleSet_iff]
    have huni := dens_bitSubsample_good_ge n 0 hnh B_safe B_hi hdisj w hW h_hi h_dup h_lo
    simp_rw [hall, hall_u] at huni ⊢
    have hnn : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹ := by positivity
    by_cases hP : (∀ j ∈ B_hi, j ∉ (Finset.univ : Finset (Fin n))) ∧
        (B_safe.filter fun j ↦ j ∈ (Finset.univ : Finset (Fin n))).card = 1 ∧
        (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
          W_max
    · have h1 : (dens (Finset.univ.filter fun _ : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          (∀ j ∈ B_hi, j ∉ (Finset.univ : Finset (Fin n))) ∧
          (B_safe.filter fun j ↦ j ∈ (Finset.univ : Finset (Fin n))).card = 1 ∧
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
            W_max) : ℝ) = 1 := by
        rw [Finset.filter_true_of_mem (fun _ _ ↦ hP), Finset.dens_univ, NNRat.cast_one]
      have h2 : (dens (Finset.univ.filter fun _ : BitString (2 ^ k_prg * (2 * (k_prg + a + d))) ↦
          (∀ j ∈ B_hi, j ∉ (Finset.univ : Finset (Fin n))) ∧
          (B_safe.filter fun j ↦ j ∈ (Finset.univ : Finset (Fin n))).card = 1 ∧
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
            W_max) : ℝ) = 1 := by
        rw [Finset.filter_true_of_mem (fun _ _ ↦ hP), Finset.dens_univ, NNRat.cast_one]
      rw [h1]; rw [h2] at huni; linarith
    · have h1 : (dens (Finset.univ.filter fun _ : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          (∀ j ∈ B_hi, j ∉ (Finset.univ : Finset (Fin n))) ∧
          (B_safe.filter fun j ↦ j ∈ (Finset.univ : Finset (Fin n))).card = 1 ∧
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
            W_max) : ℝ) = 0 := by
        rw [Finset.filter_false_of_mem (fun _ _ ↦ hP), Finset.dens_empty, NNRat.cast_zero]
      have h2 : (dens (Finset.univ.filter fun _ : BitString (2 ^ k_prg * (2 * (k_prg + a + d))) ↦
          (∀ j ∈ B_hi, j ∉ (Finset.univ : Finset (Fin n))) ∧
          (B_safe.filter fun j ↦ j ∈ (Finset.univ : Finset (Fin n))).card = 1 ∧
          (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
            W_max) : ℝ) = 0 := by
        rw [Finset.filter_false_of_mem (fun _ _ ↦ hP), Finset.dens_empty, NNRat.cast_zero]
      rw [h1]; rw [h2] at huni; linarith
  · have hh : 1 ≤ h := Nat.pos_of_ne_zero hh0
    let P := lowerSubsampleProgram n h hh hnh B_safe B_hi w W_max
    have hcardP : Fintype.card (Bool × Fin 3 × Fin (W_max + 2) × Bool) ≤ 2 ^ a := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      omega
    have habs := abs_dens_eval_bitGenerator_le_inv_two_pow k_prg a d hcardP P
    have hcard_eq1 :
        (Finset.univ.filter fun z : BitSeed (2 * (k_prg + a + d)) k_prg ↦
          (∀ j ∈ B_hi, j ∉ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z) ∧
          (B_safe.filter fun j ↦
            j ∈ nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z).card = 1 ∧
          (∑ j ∈ (nisanSubsampleSet (2 * (k_prg + a + d)) k_prg n h hnh z).filter
            (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤ W_max) =
        Finset.univ.filter fun z ↦ P.eval (bitGenerator (2 * (k_prg + a + d)) k_prg z) = true := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, eval_lowerSubsampleProgram,
        decide_eq_true_eq, nisanSubsampleSet_eq]
    have hcard_eq2 :
        (Finset.univ.filter fun y : BitString (2 ^ k_prg * (2 * (k_prg + a + d))) ↦
          (∀ j ∈ B_hi, j ∉ bitSubsampleSet n h hnh y) ∧
          (B_safe.filter fun j ↦ j ∈ bitSubsampleSet n h hnh y).card = 1 ∧
          (∑ j ∈ (bitSubsampleSet n h hnh y).filter (fun j ↦ j ∉ B_hi ∧ j ∉ B_safe), w j) ≤
            W_max) =
        Finset.univ.filter fun y ↦ P.eval y = true := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, eval_lowerSubsampleProgram,
        decide_eq_true_eq]
    rw [hcard_eq1]
    have huni := dens_bitSubsample_good_ge n h hnh B_safe B_hi hdisj w hW h_hi h_dup h_lo
    rw [hcard_eq2] at huni
    linarith [(abs_sub_le_iff.mp habs).2]

/-! ### Random boundary-shift Markov lemma -/

/-- Zero out coordinates in `E : Finset (Fin n)` from `x ∈ ℝⁿ`. -/
def zeroOutCoords {n : ℕ} (E : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ E then 0 else x j)

theorem zeroOutCoords_apply {n : ℕ} (E : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    zeroOutCoords E x j = if j ∈ E then 0 else x j := by
  rfl

/-- **Random boundary-shift Markov lemma**: if `E : Fin Q → Finset (Fin n)` covers every
coordinate `j` at most `c` times (`(Finset.univ.filter (fun u ↦ j ∈ E u)).card ≤ c`), then for any
symmetric norm `ℓ`, any vector `x ∈ ℝⁿ`, and any `t > 0`, the fraction of shifts `u : Fin Q`
losing more than `(c / (t * Q)) * ℓ(x)` is at most `t` (in particular, with `c = 2`, `t = 1 / 12`,
at least `11 / 12` of shifts satisfy `(1 - 24 / Q) * ℓ(x) ≤ ℓ(zeroOutCoords (E u) x)`). -/
theorem dens_bad_boundary_shift_le {n Q c : ℕ} (hQ : 1 ≤ Q) (ℓ : SymmetricNorm n)
    (E : Fin Q → Finset (Fin n))
    (hcov : ∀ j : Fin n, (Finset.univ.filter fun u : Fin Q ↦ j ∈ E u).card ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    (dens (Finset.univ.filter fun u : Fin Q ↦
        ℓ (zeroOutCoords (E u) x) < (1 - (c : ℝ) / (t * (Q : ℝ))) * ℓ x) : ℝ) ≤ t := by
  classical
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have havg_ge : (1 - (c : ℝ) / (Q : ℝ)) * ℓ x ≤
      ((Q : ℝ)⁻¹) * ∑ u : Fin Q, ℓ (zeroOutCoords (E u) x) := by
    have hle_sum : ℓ (((Q : ℝ)⁻¹) • ∑ u : Fin Q, zeroOutCoords (E u) (absVec x)) ≤
        ((Q : ℝ)⁻¹) * ∑ u : Fin Q, ℓ (zeroOutCoords (E u) x) := by
      rw [ℓ.map_smul_eq_mul, abs_of_pos (inv_pos.mpr hQ_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hQ_pos.le)
      refine (ℓ.map_sum_le Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have heq : zeroOutCoords (E u) (absVec x) = absVec (zeroOutCoords (E u) x) := by
        ext j; simp only [zeroOutCoords_apply, absVec_apply]; split_ifs <;> simp
      rw [heq, ℓ.map_abs']
    refine le_trans ?_ hle_sum
    by_cases hneg : 1 - (c : ℝ) / (Q : ℝ) ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hneg (ℓ.apply_nonneg x)).trans (ℓ.apply_nonneg _)
    · push Not at hneg
      rw [← abs_of_pos hneg, ← ℓ.map_smul_eq_mul]
      refine ℓ.le_of_abs_le fun j ↦ ?_
      have hcoord : (∑ u : Fin Q, zeroOutCoords (E u) (absVec x)) j =
          ∑ u : Fin Q, zeroOutCoords (E u) (absVec x) j := by
        have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
          (fun u : Fin Q ↦ zeroOutCoords (E u) (absVec x)) Finset.univ
        exact (congrFun h1 j).trans (Finset.sum_apply j Finset.univ _)
      rw [PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, hcoord]
      have hsum_j : ∑ u : Fin Q, zeroOutCoords (E u) (absVec x) j =
          ((Finset.univ.filter fun u : Fin Q ↦ j ∉ E u).card : ℝ) * |x j| := by
        have : ∀ u : Fin Q, zeroOutCoords (E u) (absVec x) j =
            if j ∉ E u then |x j| else 0 := fun u ↦ by
          simp only [zeroOutCoords_apply, absVec_apply]
          by_cases hu : j ∈ E u <;> simp [hu]
        simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_j, abs_mul, abs_of_pos hneg,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hQ_pos.le)
          (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))]
      have hcard_compl : Q - c ≤ (Finset.univ.filter fun u : Fin Q ↦ j ∉ E u).card := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun u : Fin Q ↦ j ∈ E u)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        have := hcov j
        omega
      have hcard_r : (Q : ℝ) - (c : ℝ) ≤
          ((Finset.univ.filter fun u : Fin Q ↦ j ∉ E u).card : ℝ) := by
        have hc_le_Q : c ≤ Q := by
          by_contra hgt
          push Not at hgt
          have h1 : (Q : ℝ) < (c : ℝ) := by exact_mod_cast hgt
          have h2 : 1 < (c : ℝ) / (Q : ℝ) := (one_lt_div hQ_pos).mpr h1
          linarith
        have h1 : ((Q - c : ℕ) : ℝ) ≤ ((Finset.univ.filter fun u : Fin Q ↦ j ∉ E u).card : ℝ) :=
          Nat.cast_le.mpr hcard_compl
        rwa [Nat.cast_sub hc_le_Q] at h1
      have hfrac : 1 - (c : ℝ) / (Q : ℝ) ≤
          (Q : ℝ)⁻¹ * ((Finset.univ.filter fun u : Fin Q ↦ j ∉ E u).card : ℝ) := by
        rw [inv_mul_eq_div, le_div_iff₀ hQ_pos]
        have : (1 - (c : ℝ) / (Q : ℝ)) * (Q : ℝ) = (Q : ℝ) - (c : ℝ) := by
          field_simp [hQ_pos.ne']
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
  -- Markov on `Z u = ℓ x - ℓ (zeroOutCoords (E u) x) ≥ 0`.
  have hZ_nn : ∀ u : Fin Q, 0 ≤ ℓ x - ℓ (zeroOutCoords (E u) x) := fun u ↦ by
    have hle : ℓ (zeroOutCoords (E u) x) ≤ ℓ x := ℓ.le_of_abs_le fun j ↦ by
      rw [zeroOutCoords_apply]; split_ifs <;> simp
    linarith
  have havg_Z : ((Q : ℝ)⁻¹) * ∑ u : Fin Q, (ℓ x - ℓ (zeroOutCoords (E u) x)) ≤
      ((c : ℝ) / (Q : ℝ)) * ℓ x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (Q : ℝ)⁻¹ * ((Q : ℝ) * ℓ x - ∑ u : Fin Q, ℓ (zeroOutCoords (E u) x)) =
        ℓ x - (Q : ℝ)⁻¹ * ∑ u : Fin Q, ℓ (zeroOutCoords (E u) x) := by
      field_simp [hQ_pos.ne']
    rw [h1]
    linarith
  set Bad := Finset.univ.filter fun u : Fin Q ↦
    ℓ (zeroOutCoords (E u) x) < (1 - (c : ℝ) / (t * (Q : ℝ))) * ℓ x
  by_cases hBad0 : Bad.card = 0
  · rw [Finset.nnratCast_dens, hBad0, Nat.cast_zero, zero_div]
    exact ht.le
  · have hBad_pos : 0 < Bad.card := Nat.pos_of_ne_zero hBad0
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hBad_pos
    have hu₀' := (Finset.mem_filter.mp hu₀).2
    rw [sub_mul, one_mul] at hu₀'
    have hcx_nn : 0 ≤ ((c : ℝ) / (t * (Q : ℝ))) * ℓ x :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (ℓ.apply_nonneg x)
    have hcx_pos : 0 < ((c : ℝ) / (t * (Q : ℝ))) * ℓ x := by
      refine lt_of_le_of_ne hcx_nn (fun h0 ↦ ?_)
      have havg0 : ((c : ℝ) / (Q : ℝ)) * ℓ x = 0 := by
        have : ((c : ℝ) / (Q : ℝ)) * ℓ x = t * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) := by
          field_simp [ht.ne', hQ_pos.ne']
        rw [this, ← h0, mul_zero]
      have hsum0 : ∑ u : Fin Q, (ℓ x - ℓ (zeroOutCoords (E u) x)) ≤ 0 := by
        rw [havg0] at havg_Z
        have := mul_le_mul_of_nonneg_left havg_Z hQ_pos.le
        simpa [mul_inv_cancel_left₀ hQ_pos.ne'] using this
      have hterm0 : ℓ x - ℓ (zeroOutCoords (E u₀) x) ≤ 0 :=
        (Finset.single_le_sum (fun u _ ↦ hZ_nn u) (Finset.mem_univ u₀)).trans hsum0
      linarith
    have hmarkov : (Bad.card : ℝ) * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) ≤
        ∑ u : Fin Q, (ℓ x - ℓ (zeroOutCoords (E u) x)) := by
      calc
        (Bad.card : ℝ) * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x)
            = ∑ _u ∈ Bad, (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) := by simp [Finset.sum_const]
        _ ≤ ∑ u ∈ Bad, (ℓ x - ℓ (zeroOutCoords (E u) x)) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hlt := (Finset.mem_filter.mp hu).2
              linarith
        _ ≤ ∑ u : Fin Q, (ℓ x - ℓ (zeroOutCoords (E u) x)) :=
              Finset.sum_le_univ_sum_of_nonneg hZ_nn
    rw [Finset.nnratCast_dens, Fintype.card_fin]
    have hmul : ((Bad.card : ℝ) / (Q : ℝ)) * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) ≤
        ((c : ℝ) / (Q : ℝ)) * ℓ x := by
      have h1 := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hQ_pos.le)
      have h2 := h1.trans havg_Z
      have hlhs : (Q : ℝ)⁻¹ * ((Bad.card : ℝ) * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x)) =
          ((Bad.card : ℝ) / (Q : ℝ)) * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) := by ring
      linarith
    have hrhs_eq : ((c : ℝ) / (Q : ℝ)) * ℓ x = t * (((c : ℝ) / (t * (Q : ℝ))) * ℓ x) := by
      field_simp [ht.ne', hQ_pos.ne']
    rw [hrhs_eq] at hmul
    exact le_of_mul_le_mul_right hmul hcx_pos

end Papers.arxiv_2109_01635
