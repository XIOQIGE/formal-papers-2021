module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00223.Defs
public import Papers.arxiv_2107_00223.Defs
public import Papers.arxiv_2107_00223.SelectiveNeural

import CslibFrontier.Computability.Circuit.Depth
import Papers.arxiv_2107_00223.MatrixRank
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Upper Bounds for Disjointness, Coincidence, and Equality

This module formalizes Claim 4 (`clm:g_computes_F^B`), Theorem 2 (`thm:Intro_UP`),
Theorem 7 (`thm:UB_conj`), and Theorem 8 (`thm:UB_eq`) of `arXiv:2107.00223`
(`disj.tex:145-154`, `633-655`, `815-933`), together with the Formalization Note witness
`not_exists_zero_weight_circuit_disj_one` and the joint non-vacuity witness
`exists_nondegenerate_witness_thm_Intro`.
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Claim 4 (`clm:g_computes_F^B`) and Theorems 2 & 7 (`thm:Intro_UP`, `thm:UB_conj`) -/

/-- The gate `g_j^B` from Claim 4 (`disj.tex:856-878`) for a nonempty subset `B ⊆ B_j`:
`w^x_i = |B|` on `B`, `-|B|` on `B_j \ B`, `0` outside `B_j`; `w^y_i = 1` on `B`, `0` outside `B`;
threshold `t = |B|^2 + 1`. -/
def coincidenceBlockGate {n : ℕ} (Bj B : Finset (Fin n)) : PairThresholdGate n where
  wx i := if i ∈ B then (B.card : ℤ) else if i ∈ Bj then -(B.card : ℤ) else 0
  wy i := if i ∈ B then 1 else 0
  threshold := (B.card : ℤ) ^ 2 + 1

/-- **Claim 4 (`clm:g_computes_F^B`, `disj.tex:856-915`)**: for any nonempty `B ⊆ B_j`,
`coincidenceBlockGate Bj B` evaluates to `true` if and only if `{i ∈ B_j | a_i = 1} = B` and
`∃ i ∈ B, b_i = 1`. -/
theorem coincidenceBlockGate_eval {n : ℕ} {Bj B : Finset (Fin n)}
    (hBsub : B ⊆ Bj) (hBne : B.Nonempty) (a b : Fin n → Bool) :
    (coincidenceBlockGate Bj B).eval a b = true ↔
      (Bj.filter fun i => a i = true) = B ∧ ∃ i ∈ B, b i = true := by
  have hBpos : (0 : ℤ) < B.card := Int.natCast_pos.mpr hBne.card_pos
  set Bstar := Bj.filter fun i => a i = true
  have hpot_x :
      (∑ i : Fin n, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ)) =
      (B.card : ℤ) * ((Bstar ∩ B).card : ℤ) - (B.card : ℤ) * ((Bstar \ B).card : ℤ) := by
    have hsplit : (∑ i : Fin n, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ)) =
        ∑ i ∈ Bstar, (coincidenceBlockGate Bj B).wx i := by
      calc
        ∑ i : Fin n, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ)
            = ∑ i ∈ Bstar, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Bstar) fun i _ hi => ?_
              by_cases hBj : i ∈ Bj
              · have haf : a i = false := Bool.eq_false_iff.mpr fun ht =>
                  hi (Finset.mem_filter.mpr ⟨hBj, ht⟩)
                simp [haf]
              · have hnotB : i ∉ B := fun h => hBj (hBsub h)
                simp [coincidenceBlockGate, hBj, hnotB]
        _ = ∑ i ∈ Bstar, (coincidenceBlockGate Bj B).wx i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp [(Finset.mem_filter.mp hi).2]
    rw [hsplit]
    have hsplit2 : ∑ i ∈ Bstar, (coincidenceBlockGate Bj B).wx i =
        (∑ i ∈ Bstar \ B, (coincidenceBlockGate Bj B).wx i) +
        ∑ i ∈ Bstar ∩ B, (coincidenceBlockGate Bj B).wx i := by
      conv_lhs => rw [← Finset.sdiff_union_inter Bstar B]
      exact Finset.sum_union (Finset.disjoint_sdiff_inter Bstar B)
    rw [hsplit2]
    have h1 : ∑ i ∈ Bstar ∩ B, (coincidenceBlockGate Bj B).wx i =
        (B.card : ℤ) * ((Bstar ∩ B).card : ℤ) := by
      have hc : ∀ i ∈ Bstar ∩ B, (coincidenceBlockGate Bj B).wx i = (B.card : ℤ) := fun i hi => by
        simp [coincidenceBlockGate, (Finset.mem_inter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ i ∈ Bstar \ B, (coincidenceBlockGate Bj B).wx i =
        -((B.card : ℤ) * ((Bstar \ B).card : ℤ)) := by
      have hc : ∀ i ∈ Bstar \ B, (coincidenceBlockGate Bj B).wx i = -(B.card : ℤ) := fun i hi => by
        have hmem := Finset.mem_sdiff.mp hi
        have hBj : i ∈ Bj := (Finset.mem_filter.mp hmem.1).1
        simp [coincidenceBlockGate, hmem.2, hBj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1, h2]
    ring
  have hpot_y :
      (∑ i : Fin n, (coincidenceBlockGate Bj B).wy i * ((b i).toNat : ℤ)) =
      ((B.filter fun i => b i = true).card : ℤ) := by
    calc
      ∑ i : Fin n, (coincidenceBlockGate Bj B).wy i * ((b i).toNat : ℤ)
          = ∑ i ∈ B, ((b i).toNat : ℤ) := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · refine Finset.sum_congr rfl fun i hi => by simp [coincidenceBlockGate, hi]
            · intro i _ hi; simp [coincidenceBlockGate, hi]
      _ = ((B.filter fun i => b i = true).card : ℤ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => by cases b i <;> rfl
  have hy_le : ((B.filter fun i => b i = true).card : ℤ) ≤ (B.card : ℤ) :=
    Int.ofNat_le.mpr (Finset.card_filter_le _ _)
  rw [PairThresholdGate.eval_eq_true_iff, PairThresholdGate.potential_eq_sum, hpot_x, hpot_y]
  simp only [coincidenceBlockGate]
  constructor
  · intro hge
    have hinter_le : (Bstar ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hsdiff0 : (Bstar \ B).card = 0 := by
      by_contra hne0
      have hs1 : (1 : ℤ) ≤ ((Bstar \ B).card : ℤ) := Int.ofNat_le.mpr (Nat.pos_of_ne_zero hne0)
      have hi_le : ((Bstar ∩ B).card : ℤ) ≤ (B.card : ℤ) := Int.ofNat_le.mpr hinter_le
      nlinarith
    have hsub1 : Bstar ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff0)
    have hcard_eq : (Bstar ∩ B).card = B.card := by
      by_contra hlt
      have hle1 : ((Bstar ∩ B).card : ℤ) ≤ (B.card : ℤ) - 1 := by omega
      nlinarith
    have hsub2 : B ⊆ Bstar := by
      have hEq : Bstar ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (le_of_eq hcard_eq.symm)
      intro i hi
      rw [← hEq] at hi
      exact (Finset.mem_inter.mp hi).1
    have hBeq : Bstar = B := Finset.Subset.antisymm hsub1 hsub2
    refine ⟨hBeq, ?_⟩
    have hypos : 0 < (B.filter fun i => b i = true).card := by
      have : (Bstar ∩ B).card = B.card := hcard_eq
      have : (Bstar \ B).card = 0 := hsdiff0
      have h1 : (0 : ℤ) < ((B.filter fun i => b i = true).card : ℤ) := by nlinarith
      exact Int.natCast_pos.mp h1
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hypos
    exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hBeq, i, hiB, hbi⟩
    have h1 : Bstar ∩ B = B := by rw [hBeq, Finset.inter_self]
    have h2 : Bstar \ B = ∅ := by rw [hBeq, Finset.sdiff_self]
    have hy1 : (1 : ℤ) ≤ ((B.filter fun i => b i = true).card : ℤ) :=
      Int.ofNat_le.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiB, hbi⟩⟩)
    rw [h1, h2]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    nlinarith

/-- `coincidenceBlockGate Bj B` has inhibition margin `B.card` (hence `≤ Bj.card`): its maximum
potential is `|B|^2 + |B|`, so subtracting `|B|` pushes it to `|B|^2 < |B|^2 + 1 = threshold`. -/
theorem coincidenceBlockGate_inhibitMargin {n : ℕ} {Bj B : Finset (Fin n)} (hBsub : B ⊆ Bj) :
    (coincidenceBlockGate Bj B).InhibitMargin B.card := by
  intro a b
  have hx : ∑ i : Fin n, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ) ≤
      (B.card : ℤ) ^ 2 := by
    calc
      ∑ i : Fin n, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ)
          = ∑ i ∈ Bj, (coincidenceBlockGate Bj B).wx i * ((a i).toNat : ℤ) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Bj) fun i _ hi => ?_
            have hnotB : i ∉ B := fun h => hi (hBsub h)
            simp [coincidenceBlockGate, hi, hnotB]
      _ ≤ ∑ i ∈ Bj, (if i ∈ B then (B.card : ℤ) else 0) := by
            refine Finset.sum_le_sum fun i hi => ?_
            by_cases hB : i ∈ B
            · simp only [coincidenceBlockGate, hB, ↓reduceIte]
              cases a i <;> simp
            · simp only [coincidenceBlockGate, hB, hi, ↓reduceIte]
              cases a i <;> simp
      _ = ∑ i ∈ B, (B.card : ℤ) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBsub]
      _ = (B.card : ℤ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, sq]
  have hy : ∑ i : Fin n, (coincidenceBlockGate Bj B).wy i * ((b i).toNat : ℤ) ≤ (B.card : ℤ) := by
    calc
      ∑ i : Fin n, (coincidenceBlockGate Bj B).wy i * ((b i).toNat : ℤ)
          = ∑ i ∈ B, ((b i).toNat : ℤ) := by
            symm
            rw [← Finset.sum_subset (Finset.subset_univ B)]
            · refine Finset.sum_congr rfl fun i hi => by simp [coincidenceBlockGate, hi]
            · intro i _ hi; simp [coincidenceBlockGate, hi]
      _ ≤ ∑ _i ∈ B, (1 : ℤ) := Finset.sum_le_sum fun i _ => by cases b i <;> simp
      _ = (B.card : ℤ) := by simp
  have ht : (coincidenceBlockGate Bj B).threshold = (B.card : ℤ) ^ 2 + 1 := rfl
  rw [PairThresholdGate.potential_eq_sum]
  linarith

/-- Selective neural set `S_j = {g_j^B | ∅ ⊂ B ⊆ B_j}` computing `⋁_{i ∈ B_j} (x_i ∧ y_i)` with
size `2 ^ |B_j| - 1`, weight `≤ |B_j|`, and inhibition margin `|B_j|` (`disj.tex:917-921`). -/
private noncomputable def coincidenceBlockNeuralSet {n : ℕ} (Bj : Finset (Fin n)) :
    { S : PairSelectiveNeuralSet n //
      S.size = 2 ^ Bj.card - 1 ∧
      S.HasWeightLe Bj.card ∧
      S.HasInhibitMargin Bj.card ∧
      S.Computes (fun a b => decide (∃ i ∈ Bj, a i = true ∧ b i = true)) } := by
  classical
  let nonEmptySubs := Bj.powerset.filter Finset.Nonempty
  have hcard : nonEmptySubs.card = 2 ^ Bj.card - 1 := by
    have hsplit : nonEmptySubs = Bj.powerset.erase ∅ := by
      ext B
      simp only [nonEmptySubs, Finset.mem_filter, Finset.mem_erase, Finset.nonempty_iff_ne_empty,
        and_comm]
    rw [hsplit, Finset.card_erase_of_mem (Finset.empty_mem_powerset Bj), Finset.card_powerset]
  let e : Fin (2 ^ Bj.card - 1) ≃ { B : Finset (Fin n) // B ∈ nonEmptySubs } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let gates : Fin (2 ^ Bj.card - 1) → PairThresholdGate n :=
    fun k => coincidenceBlockGate Bj (e k).1
  have hsel : ∀ a b : Fin n → Bool,
      (Finset.univ.filter fun k : Fin (2 ^ Bj.card - 1) => (gates k).eval a b = true).card ≤ 1 := by
    intro a b
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    have h1mem := Finset.mem_filter.mp (e k₁).2
    have h2mem := Finset.mem_filter.mp (e k₂).2
    have h1 := (coincidenceBlockGate_eval (Finset.mem_powerset.mp h1mem.1) h1mem.2 a b).mp
      (Finset.mem_filter.mp hk₁).2
    have h2 := (coincidenceBlockGate_eval (Finset.mem_powerset.mp h2mem.1) h2mem.2 a b).mp
      (Finset.mem_filter.mp hk₂).2
    exact e.injective (Subtype.ext (h1.1.symm.trans h2.1))
  refine ⟨⟨2 ^ Bj.card - 1, gates, hsel⟩, rfl, ?_, ?_, ?_⟩
  · intro k
    have hsub : (e k).1 ⊆ Bj := Finset.mem_powerset.mp (Finset.mem_filter.mp (e k).2).1
    have hne : (e k).1.Nonempty := (Finset.mem_filter.mp (e k).2).2
    have hcle : (e k).1.card ≤ Bj.card := Finset.card_le_card hsub
    have hpos : 1 ≤ Bj.card := Nat.lt_of_lt_of_le hne.card_pos hcle
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [gates, coincidenceBlockGate]
      split_ifs <;> simp [hcle]
    · simp only [gates, coincidenceBlockGate]
      split_ifs
      · simpa using hpos
      · simp
  · intro k a b
    have hsub : (e k).1 ⊆ Bj := Finset.mem_powerset.mp (Finset.mem_filter.mp (e k).2).1
    have hcle : ((e k).1.card : ℤ) ≤ (Bj.card : ℤ) := Int.ofNat_le.mpr (Finset.card_le_card hsub)
    linarith [coincidenceBlockGate_inhibitMargin hsub a b]
  · intro a b
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hiBj, hai, hbi⟩
      let Bstar := Bj.filter fun j => a j = true
      have hBstar_sub : Bstar ⊆ Bj := Finset.filter_subset _ _
      have hBstar_ne : Bstar.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hiBj, hai⟩⟩
      have hBstar_mem : Bstar ∈ nonEmptySubs :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBstar_sub, hBstar_ne⟩
      refine ⟨e.symm ⟨Bstar, hBstar_mem⟩, ?_⟩
      simp only [gates, Equiv.apply_symm_apply]
      exact (coincidenceBlockGate_eval hBstar_sub hBstar_ne a b).mpr
        ⟨rfl, i, Finset.mem_filter.mpr ⟨hiBj, hai⟩, hbi⟩
    · rintro ⟨k, hk⟩
      have hmem := Finset.mem_filter.mp (e k).2
      have hsub : (e k).1 ⊆ Bj := Finset.mem_powerset.mp hmem.1
      obtain ⟨hBeq, i, hiB, hbi⟩ := (coincidenceBlockGate_eval hsub hmem.2 a b).mp hk
      rw [← hBeq] at hiB
      exact ⟨i, (Finset.mem_filter.mp hiB).1, (Finset.mem_filter.mp hiB).2, hbi⟩

/-- Negating the Boolean inputs of a `PairThresholdGate` (`x_i ↦ 1 - x_i`, `y_i ↦ 1 - y_i`)
preserves weight magnitudes and inhibition margin. -/
private def PairThresholdGate.negInputs {n : ℕ} (g : PairThresholdGate n) :
    PairThresholdGate n where
  wx i := -g.wx i
  wy i := -g.wy i
  threshold := g.threshold - (∑ i : Fin n, g.wx i) - (∑ i : Fin n, g.wy i)

private theorem PairThresholdGate.negInputs_potential_sub_threshold {n : ℕ}
    (g : PairThresholdGate n) (a b : Fin n → Bool) :
    g.negInputs.potential a b - g.negInputs.threshold =
      g.potential (fun i => !a i) (fun i => !b i) - g.threshold := by
  have hx : (∑ i : Fin n, (-g.wx i) * ((a i).toNat : ℤ)) + ∑ i : Fin n, g.wx i =
      ∑ i : Fin n, g.wx i * (((!a i).toNat : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases a i <;> simp
  have hy : (∑ i : Fin n, (-g.wy i) * ((b i).toNat : ℤ)) + ∑ i : Fin n, g.wy i =
      ∑ i : Fin n, g.wy i * (((!b i).toNat : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases b i <;> simp
  rw [PairThresholdGate.potential_eq_sum, PairThresholdGate.potential_eq_sum]
  dsimp only [PairThresholdGate.negInputs]
  linarith

private theorem PairThresholdGate.negInputs_eval {n : ℕ} (g : PairThresholdGate n)
    (a b : Fin n → Bool) :
    g.negInputs.eval a b = g.eval (fun i => !a i) (fun i => !b i) := by
  have hpot := g.negInputs_potential_sub_threshold a b
  rw [Bool.eq_iff_iff, PairThresholdGate.eval_eq_true_iff, PairThresholdGate.eval_eq_true_iff]
  omega

private theorem PairThresholdGate.negInputs_inhibitMargin {n M : ℕ} {g : PairThresholdGate n}
    (hM : g.InhibitMargin M) : g.negInputs.InhibitMargin M := by
  intro a b
  have hpot := g.negInputs_potential_sub_threshold a b
  linarith [hM (fun i => !a i) (fun i => !b i)]

/-- General ceiling upper bound covering `DISJ_n`, `¬DISJ_n` (`coincidence`), and `CD_n` for all
`1 ≤ n`, `2 ≤ e`, `2 ≤ d` with `z = (e - 1) * (d - 1)` and `q = (n + z - 1) / z`. -/
theorem thm_UB_disj_family_ceil {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (negated flipInputs : Bool) :
    let z := (e - 1) * (d - 1)
    let q := (n + z - 1) / z
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size ≤ z * 2 ^ q ∧
      c.depth ≤ d ∧
      (z ≤ n → c.depth = d) ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program q ∧
      Computes c (fun a b =>
        let a' := if flipInputs then (fun i => !a i) else a
        let b' := if flipInputs then (fun i => !b i) else b
        if negated then disj n a' b' else coincidence n a' b') := by
  classical
  intro z q
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (by omega)
  have hq : 1 ≤ q := Nat.div_pos (by omega) hz
  let idxEquiv : Fin (d - 1) × Fin (e - 1) ≃ Fin z :=
    (Equiv.prodComm (Fin (d - 1)) (Fin (e - 1))).trans finProdFinEquiv
  let B : Fin (d - 1) → Fin (e - 1) → Finset (Fin n) :=
    fun l k => balancedBlock n z (idxEquiv (l, k))
  let fsBase : Fin (d - 1) → Fin (e - 1) → (Fin n → Bool) → (Fin n → Bool) → Bool :=
    fun l k a b =>
      let a' := if flipInputs then (fun i => !a i) else a
      let b' := if flipInputs then (fun i => !b i) else b
      decide (∃ i ∈ B l k, a' i = true ∧ b' i = true)
  let S : Fin (d - 1) → Fin (e - 1) → PairSelectiveNeuralSet n := fun l k =>
    let base := (coincidenceBlockNeuralSet (B l k)).1
    { size := base.size
      gates := fun i => if flipInputs then (base.gates i).negInputs else base.gates i
      selective := fun a b => by
        cases flipInputs
        · simpa using base.selective a b
        · simpa [PairThresholdGate.negInputs_eval] using
            base.selective (fun i => !a i) (fun i => !b i) }
  have hcomp : ∀ l k, (S l k).Computes (fsBase l k) := by
    intro l k a b
    have hbase := (coincidenceBlockNeuralSet (B l k)).2.2.2.2
    cases flipInputs
    · simpa [S, fsBase] using hbase a b
    · simpa [S, fsBase, PairThresholdGate.negInputs_eval] using
        hbase (fun i => !a i) (fun i => !b i)
  have hw : ∀ l k, (S l k).HasWeightLe q := by
    intro l k t
    have hcard : (B l k).card ≤ q := card_balancedBlock_le n z hz (idxEquiv (l, k))
    have hbw := (coincidenceBlockNeuralSet (B l k)).2.2.1 t
    cases flipInputs
    · exact ⟨fun i => (hbw.1 i).trans (Int.ofNat_le.mpr hcard),
        fun i => (hbw.2 i).trans (Int.ofNat_le.mpr hcard)⟩
    · refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa [S, PairThresholdGate.negInputs] using (hbw.1 i).trans (Int.ofNat_le.mpr hcard)
      · simpa [S, PairThresholdGate.negInputs] using (hbw.2 i).trans (Int.ofNat_le.mpr hcard)
  have hM : ∀ l k, (S l k).HasInhibitMargin q := by
    intro l k t
    have hcard : (B l k).card ≤ q := card_balancedBlock_le n z hz (idxEquiv (l, k))
    have hbm := (coincidenceBlockNeuralSet (B l k)).2.2.2.1 t
    have hbm' : ((coincidenceBlockNeuralSet (B l k)).1.gates t).InhibitMargin q := fun a b => by
      have : ((B l k).card : ℤ) ≤ (q : ℤ) := Int.ofNat_le.mpr hcard
      linarith [hbm a b]
    cases flipInputs
    · simpa [S] using hbm'
    · simpa [S] using PairThresholdGate.negInputs_inhibitMargin hbm'
  obtain ⟨c, hout, hcs, hcd, hcdeq, hce, hcw, hcc⟩ :=
    exists_layeredCircuit_of_neuralSets he hd negated fsBase S hcomp hw hM
  have hsize_le : c.size ≤ z * 2 ^ q := by
    have hsum : ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S l k).size ≤ z * (2 ^ q - 1) := by
      calc
        ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S l k).size
            ≤ ∑ _l : Fin (d - 1), ∑ _k : Fin (e - 1), (2 ^ q - 1) := by
              refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
              have hsz : (S l k).size = 2 ^ (B l k).card - 1 := by
                have hb := (coincidenceBlockNeuralSet (B l k)).2.1
                cases flipInputs <;> exact hb
              rw [hsz]
              exact Nat.sub_le_sub_right
                (Nat.pow_le_pow_right (by omega) (card_balancedBlock_le n z hz _)) 1
        _ = (d - 1) * ((e - 1) * (2 ^ q - 1)) := by simp
        _ = z * (2 ^ q - 1) := by simp only [z]; ring
    have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have hmul : z * (2 ^ q - 1) + 1 ≤ z * 2 ^ q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : z ≤ z * 2 ^ q := Nat.le_mul_of_pos_right z (Nat.two_pow_pos q)
      omega
    omega
  have hdeq : z ≤ n → c.depth = d := by
    intro hzn
    apply hcdeq
    intro l
    have hne := balancedBlock_nonempty n z hzn (idxEquiv (l, ⟨0, by omega⟩))
    have hsz : (S l ⟨0, by omega⟩).size = 2 ^ (B l ⟨0, by omega⟩).card - 1 := by
      have hb := (coincidenceBlockNeuralSet (B l ⟨0, by omega⟩)).2.1
      cases flipInputs <;> exact hb
    have hpos : 0 < (S l ⟨0, by omega⟩).size := by
      rw [hsz]
      have h2 : 2 ≤ 2 ^ (B l ⟨0, by omega⟩).card := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (B l ⟨0, by omega⟩).card := Nat.pow_le_pow_right (by omega) hne.card_pos
      omega
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun k => (S l k).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _))
  have hmax : max (max q q) 1 = q := by omega
  rw [hmax] at hcw
  refine ⟨c, hout, hsize_le, hcd, hdeq, hce, hcw, computes_iff.mpr fun a b => ?_⟩
  rw [computes_iff.mp hcc a b]
  have hex : (∃ l k, fsBase l k a b = true) ↔
      coincidence n (if flipInputs then (fun i => !a i) else a)
        (if flipInputs then (fun i => !b i) else b) = true := by
    rw [coincidence_eq_true_iff]
    constructor
    · rintro ⟨l, k, h⟩
      simp only [fsBase, decide_eq_true_eq] at h
      obtain ⟨i, _, ha', hb'⟩ := h
      exact ⟨i, ha', hb'⟩
    · rintro ⟨i, ha', hb'⟩
      have hmem := balancedBlock_biUnion n z hz
      have hi : i ∈ Finset.univ.biUnion (balancedBlock n z) := by rw [hmem]; exact Finset.mem_univ i
      obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
      refine ⟨(idxEquiv.symm j).1, (idxEquiv.symm j).2, ?_⟩
      simp only [fsBase, decide_eq_true_eq]
      exact ⟨i, by simpa [B] using hij, ha', hb'⟩
  cases negated
  · rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, hex]
  · simp only [coincidence_eq_not_disj, Bool.not_eq_true'] at hex
    rw [Bool.eq_iff_iff]
    simp only [↓reduceIte, Bool.not_eq_true', hex, Bool.eq_false_iff, ne_eq, decide_eq_true_eq,
      not_not]

/-- Exact-divisibility specialization of `thm_UB_disj_family_ceil` when `(e - 1) * (d - 1) ∣ n`. -/
private theorem thm_UB_disj_family_of_dvd {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n) (negated flipInputs : Bool) :
    let z := (e - 1) * (d - 1)
    ∃ c : ThresholdCircuit n, HasGateOutput c ∧ c.size ≤ z * 2 ^ (n / z) ∧ c.depth = d ∧
      energy c ≤ e ∧ HasSimpleIntWeightsLe c.program ((n / z) ^ 2) ∧
      Computes c (fun a b =>
        let a' := if flipInputs then (fun i => !a i) else a
        let b' := if flipInputs then (fun i => !b i) else b
        if negated then disj n a' b' else coincidence n a' b') := by
  intro z
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (by omega)
  have hzn : z ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hceil : (n + (e - 1) * (d - 1) - 1) / ((e - 1) * (d - 1)) = n / z :=
    ceil_div_eq_div_of_dvd hz hdvd
  obtain ⟨c, hout, hcs, _, hcdeq, hce, hcw, hcc⟩ :=
    thm_UB_disj_family_ceil hn he hd negated flipInputs
  rw [hceil] at hcs hcw
  exact ⟨c, hout, hcs, hcdeq hzn, hce, hcw.mono (Nat.le_self_pow (by decide : 2 ≠ 0) _), hcc⟩

/-- **Theorem 2 (`thm:Intro_UP`, `disj.tex:145-154`)**: for any `2 ≤ e`, `2 ≤ d`, and `1 ≤ n`
divisible by `z = (e - 1) * (d - 1)`, `DISJ_n` is computable by a threshold circuit of size
`≤ z * 2 ^ (n / z)`, depth `d`, energy `≤ e`, and weight `≤ (n / z) ^ 2`. -/
theorem thm_Intro_UP {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n) :
    let z := (e - 1) * (d - 1)
    ∃ c : ThresholdCircuit n, HasGateOutput c ∧ c.size ≤ z * 2 ^ (n / z) ∧ c.depth = d ∧
      energy c ≤ e ∧ HasSimpleIntWeightsLe c.program ((n / z) ^ 2) ∧ Computes c (disj n) := by
  simpa using thm_UB_disj_family_of_dvd hn he hd hdvd true false

/-- **Theorem 7 (`thm:UB_conj`, `disj.tex:633-642`)** for `CD_n` (`disj.tex:126`): for any `2 ≤ e`,
`2 ≤ d`, and `1 ≤ n` divisible by `z = (e - 1) * (d - 1)`, `CD_n` is computable by a threshold
circuit of size `≤ z * 2 ^ (n / z)`, depth `d`, energy `≤ e`, and weight `≤ (n / z) ^ 2`. -/
theorem thm_UB_conj {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n) :
    let z := (e - 1) * (d - 1)
    ∃ c : ThresholdCircuit n, HasGateOutput c ∧ c.size ≤ z * 2 ^ (n / z) ∧ c.depth = d ∧
      energy c ≤ e ∧ HasSimpleIntWeightsLe c.program ((n / z) ^ 2) ∧ Computes c (cd n) := by
  obtain ⟨c, hout, hcs, hcd, hce, hcw, hcc⟩ := thm_UB_disj_family_of_dvd hn he hd hdvd true true
  refine ⟨c, hout, hcs, hcd, hce, hcw, computes_iff.mpr fun a b => ?_⟩
  simpa [cd_eq_disj_not] using computes_iff.mp hcc a b

/-- **Theorem 7 (`thm:UB_conj`, `disj.tex:633-642,820`)** for the Boolean complement
`¬DISJ_n(x, y) = ⋁_{i=1}^n (x_i ∧ y_i)`. -/
theorem thm_UB_coincidence {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n) :
    let z := (e - 1) * (d - 1)
    ∃ c : ThresholdCircuit n, HasGateOutput c ∧ c.size ≤ z * 2 ^ (n / z) ∧ c.depth = d ∧
      energy c ≤ e ∧ HasSimpleIntWeightsLe c.program ((n / z) ^ 2) ∧
      Computes c (coincidence n) := by
  simpa using thm_UB_disj_family_of_dvd hn he hd hdvd false false

/-! ### Theorem 8 (`thm:UB_eq`): Upper Bound for Equality `EQ_n` -/

/-- DNF selective neural set computing `⋁_{i ∈ B_j} (x_i ⊕ y_i)` with size
`2 ^ (2 * |B_j|) - 2 ^ |B_j|`, weight `≤ 1`, and inhibition margin `1` (`disj.tex:923-933`). -/
private noncomputable def neqBlockNeuralSet {n : ℕ} (Bj : Finset (Fin n)) :
    { S : PairSelectiveNeuralSet n //
      S.size = 2 ^ (2 * Bj.card) - 2 ^ Bj.card ∧
      S.HasWeightLe 1 ∧
      S.HasInhibitMargin 1 ∧
      S.Computes (fun a b => decide (∃ i ∈ Bj, a i ≠ b i)) } := by
  classical
  let DiffPairs := (Finset.univ : Finset ((Bj → Bool) × (Bj → Bool))).filter
    fun pq => pq.1 ≠ pq.2
  have hcard : DiffPairs.card = 2 ^ (2 * Bj.card) - 2 ^ Bj.card := by
    have hdiag : ((Finset.univ : Finset ((Bj → Bool) × (Bj → Bool))).filter
        fun pq => pq.1 = pq.2).card = 2 ^ Bj.card := by
      have himg : (Finset.univ : Finset ((Bj → Bool) × (Bj → Bool))).filter
          (fun pq => pq.1 = pq.2) =
          (Finset.univ : Finset (Bj → Bool)).image fun p => (p, p) := by
        ext ⟨p, q⟩
        simp [eq_comm]
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ((Bj → Bool) × (Bj → Bool)))) (fun pq => pq.1 = pq.2)
    have huniv : (Finset.univ : Finset ((Bj → Bool) × (Bj → Bool))).card = 2 ^ (2 * Bj.card) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, ← pow_add, two_mul]
    rw [hdiag, huniv] at hsum
    change ((Finset.univ : Finset ((Bj → Bool) × (Bj → Bool))).filter
      fun pq => ¬pq.1 = pq.2).card = _
    omega
  let e : Fin (2 ^ (2 * Bj.card) - 2 ^ Bj.card) ≃ { pq // pq ∈ DiffPairs } :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let gateOf (p q : Bj → Bool) : PairThresholdGate n :=
    { wx := fun i => if h : i ∈ Bj then (if p ⟨i, h⟩ then 1 else -1) else 0
      wy := fun i => if h : i ∈ Bj then (if q ⟨i, h⟩ then 1 else -1) else 0
      threshold := (BitString.weight p : ℤ) + (BitString.weight q : ℤ) }
  have hpot_le : ∀ (p q : Bj → Bool) (a b : Fin n → Bool),
      (gateOf p q).potential a b ≤ (gateOf p q).threshold := by
    intro p q a b
    have hx : ∑ i : Fin n, (gateOf p q).wx i * ((a i).toNat : ℤ) ≤ (BitString.weight p : ℤ) := by
      rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
      calc
        ∑ i : Fin n, (gateOf p q).wx i * ((a i).toNat : ℤ)
            = ∑ i ∈ Bj, (gateOf p q).wx i * ((a i).toNat : ℤ) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Bj) fun i _ hi => ?_
              simp [gateOf, hi]
        _ = ∑ i : Bj, (if p i then (1 : ℤ) else -1) * ((a i.1).toNat : ℤ) := by
              rw [← Finset.sum_coe_sort Bj]
              refine Finset.sum_congr rfl fun i _ => by simp [gateOf, i.2]
        _ ≤ ∑ i : Bj, ((p i).toNat : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              cases p i <;> cases a i.1 <;> simp
    have hy : ∑ i : Fin n, (gateOf p q).wy i * ((b i).toNat : ℤ) ≤ (BitString.weight q : ℤ) := by
      rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
      calc
        ∑ i : Fin n, (gateOf p q).wy i * ((b i).toNat : ℤ)
            = ∑ i ∈ Bj, (gateOf p q).wy i * ((b i).toNat : ℤ) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Bj) fun i _ hi => ?_
              simp [gateOf, hi]
        _ = ∑ i : Bj, (if q i then (1 : ℤ) else -1) * ((b i.1).toNat : ℤ) := by
              rw [← Finset.sum_coe_sort Bj]
              refine Finset.sum_congr rfl fun i _ => by simp [gateOf, i.2]
        _ ≤ ∑ i : Bj, ((q i).toNat : ℤ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              cases q i <;> cases b i.1 <;> simp
    rw [PairThresholdGate.potential_eq_sum]
    dsimp only [gateOf]
    linarith
  have heval_gate : ∀ (p q : Bj → Bool) (a b : Fin n → Bool),
      (gateOf p q).eval a b = true ↔ (∀ i : Bj, a i.1 = p i) ∧ (∀ i : Bj, b i.1 = q i) := by
    intro p q a b
    rw [PairThresholdGate.eval_eq_true_iff]
    have hx_eq : ∑ i : Fin n, (gateOf p q).wx i * ((a i).toNat : ℤ) =
        ∑ i : Bj, (if p i then (1 : ℤ) else -1) * ((a i.1).toNat : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Bj) (fun i _ hi => by simp [gateOf, hi]),
        ← Finset.sum_coe_sort Bj]
      refine Finset.sum_congr rfl fun i _ => by simp [gateOf, i.2]
    have hy_eq : ∑ i : Fin n, (gateOf p q).wy i * ((b i).toNat : ℤ) =
        ∑ i : Bj, (if q i then (1 : ℤ) else -1) * ((b i.1).toNat : ℤ) := by
      rw [← Finset.sum_subset (Finset.subset_univ Bj) (fun i _ hi => by simp [gateOf, hi]),
        ← Finset.sum_coe_sort Bj]
      refine Finset.sum_congr rfl fun i _ => by simp [gateOf, i.2]
    rw [PairThresholdGate.potential_eq_sum, hx_eq, hy_eq]
    simp only [gateOf, BitString.weight_eq_sum_toNat, Nat.cast_sum]
    have hle_x : ∑ i : Bj, (if p i then (1 : ℤ) else -1) * ((a i.1).toNat : ℤ) ≤
        ∑ i : Bj, ((p i).toNat : ℤ) :=
      Finset.sum_le_sum fun i _ => by cases p i <;> cases a i.1 <;> simp
    have hle_y : ∑ i : Bj, (if q i then (1 : ℤ) else -1) * ((b i.1).toNat : ℤ) ≤
        ∑ i : Bj, ((q i).toNat : ℤ) :=
      Finset.sum_le_sum fun i _ => by cases q i <;> cases b i.1 <;> simp
    constructor
    · intro hge
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_contra hne
        have hlt : ∑ j : Bj, (if p j then (1 : ℤ) else -1) * ((a j.1).toNat : ℤ) <
            ∑ j : Bj, ((p j).toNat : ℤ) :=
          Finset.sum_lt_sum (fun j _ => by cases p j <;> cases a j.1 <;> simp)
            ⟨i, Finset.mem_univ i, by cases hp : p i <;> cases ha : a i.1 <;> simp_all⟩
        linarith
      · by_contra hne
        have hlt : ∑ j : Bj, (if q j then (1 : ℤ) else -1) * ((b j.1).toNat : ℤ) <
            ∑ j : Bj, ((q j).toNat : ℤ) :=
          Finset.sum_lt_sum (fun j _ => by cases q j <;> cases b j.1 <;> simp)
            ⟨i, Finset.mem_univ i, by cases hq : q i <;> cases hb : b i.1 <;> simp_all⟩
        linarith
    · rintro ⟨ha, hb⟩
      have hx1 : ∑ i : Bj, (if p i then (1 : ℤ) else -1) * ((a i.1).toNat : ℤ) =
          ∑ i : Bj, ((p i).toNat : ℤ) :=
        Finset.sum_congr rfl fun i _ => by rw [ha i]; cases p i <;> simp
      have hy1 : ∑ i : Bj, (if q i then (1 : ℤ) else -1) * ((b i.1).toNat : ℤ) =
          ∑ i : Bj, ((q i).toNat : ℤ) :=
        Finset.sum_congr rfl fun i _ => by rw [hb i]; cases q i <;> simp
      linarith
  let gates : Fin (2 ^ (2 * Bj.card) - 2 ^ Bj.card) → PairThresholdGate n :=
    fun k => gateOf (e k).1.1 (e k).1.2
  refine ⟨⟨2 ^ (2 * Bj.card) - 2 ^ Bj.card, gates, fun a b => ?_⟩, rfl, ?_, ?_, ?_⟩
  · refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    obtain ⟨ha₁, hb₁⟩ := (heval_gate _ _ a b).mp (Finset.mem_filter.mp hk₁).2
    obtain ⟨ha₂, hb₂⟩ := (heval_gate _ _ a b).mp (Finset.mem_filter.mp hk₂).2
    apply e.injective
    apply Subtype.ext
    exact Prod.ext (funext fun i => (ha₁ i).symm.trans (ha₂ i))
      (funext fun i => (hb₁ i).symm.trans (hb₂ i))
  · intro k
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [gates, gateOf]
      split_ifs <;> norm_num
    · simp only [gates, gateOf]
      split_ifs <;> norm_num
  · intro k a b
    dsimp only [gates]
    simp only [Nat.cast_one]
    linarith [hpot_le (e k).1.1 (e k).1.2 a b]
  · intro a b
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hiBj, hne⟩
      let p : Bj → Bool := fun j => a j.1
      let q : Bj → Bool := fun j => b j.1
      have hpq : p ≠ q := fun h => hne (congrFun h ⟨i, hiBj⟩)
      have hmem : (p, q) ∈ DiffPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩
      refine ⟨e.symm ⟨(p, q), hmem⟩, ?_⟩
      simp only [gates, Equiv.apply_symm_apply]
      exact (heval_gate p q a b).mpr ⟨fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨k, hk⟩
      obtain ⟨ha, hb⟩ := (heval_gate _ _ a b).mp hk
      have hne : (e k).1.1 ≠ (e k).1.2 := (Finset.mem_filter.mp (e k).2).2
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i.1, i.2, by rw [ha i, hb i]; exact hi⟩

/-- **Theorem 8 (`thm:UB_eq`, general ceiling form, `disj.tex:645-654`)**: for any `1 ≤ n`,
`2 ≤ e`, `2 ≤ d` with `z = (e - 1) * (d - 1)` and `q = (n + z - 1) / z`, `EQ_n` is computable
by a threshold circuit of size `≤ z * 2 ^ (2 * q)`, depth `≤ d` (and `= d` if `z ≤ n`), energy
`≤ e`, and weight `≤ 1` (hence `≤ q`). -/
theorem thm_UB_eq_ceil {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d) :
    let z := (e - 1) * (d - 1)
    let q := (n + z - 1) / z
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size ≤ z * 2 ^ (2 * q) ∧
      c.depth ≤ d ∧
      (z ≤ n → c.depth = d) ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program 1 ∧
      Computes c (eqFun n) := by
  classical
  intro z q
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (by omega)
  have hq : 1 ≤ q := Nat.div_pos (by omega) hz
  let idxEquiv : Fin (d - 1) × Fin (e - 1) ≃ Fin z :=
    (Equiv.prodComm (Fin (d - 1)) (Fin (e - 1))).trans finProdFinEquiv
  let B : Fin (d - 1) → Fin (e - 1) → Finset (Fin n) :=
    fun l k => balancedBlock n z (idxEquiv (l, k))
  let fs : Fin (d - 1) → Fin (e - 1) → (Fin n → Bool) → (Fin n → Bool) → Bool :=
    fun l k a b => decide (∃ i ∈ B l k, a i ≠ b i)
  let S : Fin (d - 1) → Fin (e - 1) → PairSelectiveNeuralSet n :=
    fun l k => (neqBlockNeuralSet (B l k)).1
  obtain ⟨c, hout, hcs, hcd, hcdeq, hce, hcw, hcc⟩ :=
    exists_layeredCircuit_of_neuralSets he hd true fs S
      (fun l k => (neqBlockNeuralSet (B l k)).2.2.2.2)
      (fun l k => (neqBlockNeuralSet (B l k)).2.2.1)
      (fun l k => (neqBlockNeuralSet (B l k)).2.2.2.1)
  have hsize_le : c.size ≤ z * 2 ^ (2 * q) := by
    have hsum : ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S l k).size ≤ z * (2 ^ (2 * q) - 1) := by
      calc
        ∑ l : Fin (d - 1), ∑ k : Fin (e - 1), (S l k).size
            ≤ ∑ _l : Fin (d - 1), ∑ _k : Fin (e - 1), (2 ^ (2 * q) - 1) := by
              refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
              rw [(neqBlockNeuralSet (B l k)).2.1]
              have hcard : (B l k).card ≤ q := card_balancedBlock_le n z hz (idxEquiv (l, k))
              have h1 : 1 ≤ 2 ^ (B l k).card := Nat.one_le_two_pow
              have h2 : 2 ^ (2 * (B l k).card) ≤ 2 ^ (2 * q) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
        _ = (d - 1) * ((e - 1) * (2 ^ (2 * q) - 1)) := by simp
        _ = z * (2 ^ (2 * q) - 1) := by simp only [z]; ring
    have hmul : z * (2 ^ (2 * q) - 1) + 1 ≤ z * 2 ^ (2 * q) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have : z ≤ z * 2 ^ (2 * q) := Nat.le_mul_of_pos_right z (Nat.two_pow_pos _)
      omega
    omega
  have hdeq : z ≤ n → c.depth = d := by
    intro hzn
    apply hcdeq
    intro l
    have hne : (B l ⟨0, by omega⟩).Nonempty :=
      balancedBlock_nonempty n z hzn (idxEquiv (l, ⟨0, by omega⟩))
    have hsz := (neqBlockNeuralSet (B l ⟨0, by omega⟩)).2.1
    have hpos : 0 < (S l ⟨0, by omega⟩).size := by
      change 0 < (neqBlockNeuralSet (B l ⟨0, by omega⟩)).1.size
      rw [hsz]
      have hlt : 2 ^ (B l ⟨0, by omega⟩).card < 2 ^ (2 * (B l ⟨0, by omega⟩).card) :=
        Nat.pow_lt_pow_right (by omega) (by have := hne.card_pos; omega)
      omega
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (f := fun k => (S l k).size) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _))
  refine ⟨c, hout, hsize_le, hcd, hdeq, hce, by simpa using hcw, computes_iff.mpr fun a b => ?_⟩
  rw [computes_iff.mp hcc a b, Bool.eq_iff_iff, eqFun_eq_true_iff]
  simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, fs, decide_eq_true_eq]
  constructor
  · intro h i
    by_contra hne
    have hmem := balancedBlock_biUnion n z hz
    have hi : i ∈ Finset.univ.biUnion (balancedBlock n z) := by rw [hmem]; exact Finset.mem_univ i
    obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
    exact h ⟨(idxEquiv.symm j).1, (idxEquiv.symm j).2, i, by simpa [B] using hij, hne⟩
  · rintro hall ⟨l, k, i, _, hne⟩
    exact hne (hall i)

/-- **Theorem 8 (`thm:UB_eq`, exact divisibility form, `disj.tex:645-654`)**: for any `2 ≤ e`,
`2 ≤ d`, and `1 ≤ n` divisible by `z = (e - 1) * (d - 1)`, `EQ_n` is computable by a threshold
circuit of size `≤ z * 2 ^ (2 * (n / z))`, depth `d`, energy `≤ e`, and weight `≤ n / z`. -/
theorem thm_UB_eq {n e d : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e) (hd : 2 ≤ d)
    (hdvd : (e - 1) * (d - 1) ∣ n) :
    let z := (e - 1) * (d - 1)
    ∃ c : ThresholdCircuit n,
      HasGateOutput c ∧
      c.size ≤ z * 2 ^ (2 * (n / z)) ∧
      c.depth = d ∧
      energy c ≤ e ∧
      HasSimpleIntWeightsLe c.program (n / z) ∧
      Computes c (eqFun n) := by
  intro z
  have hz : 1 ≤ z := Nat.mul_pos (by omega) (by omega)
  have hzn : z ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hceil : (n + (e - 1) * (d - 1) - 1) / ((e - 1) * (d - 1)) = n / z :=
    ceil_div_eq_div_of_dvd hz hdvd
  have hq : 1 ≤ n / z := Nat.div_pos hzn hz
  obtain ⟨c, hout, hcs, _, hcdeq, hce, hcw, hcc⟩ := thm_UB_eq_ceil hn he hd
  simp only [hceil] at hcs
  exact ⟨c, hout, hcs, hcdeq hzn, hce, hcw.mono hq, hcc⟩

/-! ### Formalization Note Witness: Why `z ≤ n` Is Required for Unrounded Weight Bounds -/

/-- Any threshold circuit with integer weight bound `0` and gate output computes a constant Boolean
function. -/
theorem evalPair_const_of_hasIntWeightsLe_zero {n : ℕ} (c : ThresholdCircuit n)
    (hout : HasGateOutput c) (hw : HasIntWeightsLe c.program 0) :
    ∀ a₁ b₁ a₂ b₂ : Fin n → Bool, evalPair c a₁ b₁ = evalPair c a₂ b₂ := by
  obtain ⟨gclf, hgclf⟩ := hasGateOutput_iff.mp hout
  have hall : ∀ x₁ x₂ : Fin (2 * n) → Bool,
      c.program.eval WeightedThreshold.interpretation x₁ =
        c.program.eval WeightedThreshold.interpretation x₂ := by
    intro x₁ x₂
    funext gate
    rw [WeightedThreshold.eval_gate_eq, WeightedThreshold.eval_gate_eq]
    have hi0 : ∀ i, WeightedThreshold.inputWeight c.program gate i = 0 := by
      intro i
      obtain ⟨k, hk, hle⟩ := hw.inputWeight_int gate i
      have hk0 : k = 0 := abs_nonpos_iff.mp hle
      simp [hk, hk0]
    have hg0 : ∀ j, WeightedThreshold.gateWeight c.program gate j = 0 := by
      intro j
      obtain ⟨k, hk, hle⟩ := hw.gateWeight_int gate j
      have hk0 : k = 0 := abs_nonpos_iff.mp hle
      simp [hk, hk0]
    simp [hi0, hg0]
  intro a₁ b₁ a₂ b₂
  rw [evalPair_of_output_eq_gate hgclf, evalPair_of_output_eq_gate hgclf]
  exact congrFun (hall _ _) gclf

/-- Formalization Note witness (`disj.tex:145-154,633-654`): when `n = 1`, `e = 3`, `d = 3`, we
have `z = (e - 1) * (d - 1) = 4 > n`, so `(n / z : ℝ)^2 = 1/16 < 1` and `(n / z : ℝ) = 1/4 < 1`
force integer weight `w = 0`, yet no weight-`0` threshold circuit computes `DISJ_1`, `CD_1`, or
`EQ_1`. -/
theorem not_exists_zero_weight_circuit_disj_one :
    (¬ ∃ c : ThresholdCircuit 1, HasGateOutput c ∧ HasIntWeightsLe c.program 0 ∧
        Computes c (disj 1)) ∧
    (¬ ∃ c : ThresholdCircuit 1, HasGateOutput c ∧ HasIntWeightsLe c.program 0 ∧
        Computes c (cd 1)) ∧
    (¬ ∃ c : ThresholdCircuit 1, HasGateOutput c ∧ HasIntWeightsLe c.program 0 ∧
        Computes c (eqFun 1)) := by
  let v0 : Fin 1 → Bool := fun _ => false
  let v1 : Fin 1 → Bool := fun _ => true
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hout, hw, hcomp⟩
    have heq := evalPair_const_of_hasIntWeightsLe_zero c hout hw v0 v0 v1 v1
    rw [computes_iff.mp hcomp, computes_iff.mp hcomp] at heq
    have h0 : disj 1 v0 v0 = true := (disj_eq_true_iff v0 v0).mpr fun _ => Or.inl rfl
    have h1 : disj 1 v1 v1 = false := Bool.eq_false_iff.mpr fun h => by
      have := (disj_eq_true_iff v1 v1).mp h 0
      simp [v1] at this
    rw [h0, h1] at heq
    exact Bool.noConfusion heq
  · rintro ⟨c, hout, hw, hcomp⟩
    have heq := evalPair_const_of_hasIntWeightsLe_zero c hout hw v0 v0 v1 v1
    rw [computes_iff.mp hcomp, computes_iff.mp hcomp] at heq
    have h0 : cd 1 v0 v0 = false := Bool.eq_false_iff.mpr fun h => by
      have := (cd_eq_true_iff v0 v0).mp h 0
      simp [v0] at this
    have h1 : cd 1 v1 v1 = true := (cd_eq_true_iff v1 v1).mpr fun _ => Or.inl rfl
    rw [h0, h1] at heq
    exact Bool.noConfusion heq
  · rintro ⟨c, hout, hw, hcomp⟩
    have heq := evalPair_const_of_hasIntWeightsLe_zero c hout hw v0 v0 v0 v1
    rw [computes_iff.mp hcomp, computes_iff.mp hcomp] at heq
    have h0 : eqFun 1 v0 v0 = true := (eqFun_eq_true_iff v0 v0).mpr fun _ => rfl
    have h1 : eqFun 1 v0 v1 = false := Bool.eq_false_iff.mpr fun h => by
      have := (eqFun_eq_true_iff v0 v1).mp h 0
      simp [v0, v1] at this
    rw [h0, h1] at heq
    exact Bool.noConfusion heq

/-- Joint non-vacuity witness for Theorem 1 (`thm:Intro`) and Corollary 1 (`cor:LB_conj`):
there exists a non-degenerate threshold circuit on `2 * 9 = 18` inputs computing `CD_9` with
`2 ≤ size ≤ 18`, `depth = 2`, `energy ≤ 10`, and `weight ≤ 1`, whose communication matrix has
rank `512 = 2 ^ 9`. -/
theorem exists_nondegenerate_witness_thm_Intro :
    ∃ c : ThresholdCircuit 9,
      HasGateOutput c ∧
      2 ≤ c.size ∧ c.size ≤ 18 ∧
      c.depth = 2 ∧
      energy c ≤ 10 ∧
      HasIntWeightsLe c.program 1 ∧
      Computes c (cd 9) ∧
      (circuitCommMatrix c).rank = 512 := by
  obtain ⟨c, hout, hcs, hcd, hce, hcw, hcc⟩ :=
    thm_UB_conj (n := 9) (e := 10) (d := 2) (by omega) (by omega) (by omega) (by decide)
  have hge2 : 2 ≤ c.size := by
    by_contra hlt
    have hle1 : c.size ≤ 1 := by omega
    obtain ⟨gclf, hgclf⟩ := hasGateOutput_iff.mp hout
    have hdepth1 : c.depth = 1 := by
      have h1 := c.depthWith_eq_sup 1
      rw [Circuit.depthWith_one] at h1
      rw [h1]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup_singleton,
        Program.wireDepthsWith_one, hgclf, Program.wireDepths, Wire.elim_gate]
      have hpos_sz : 0 < c.size := Fin.pos gclf
      have hsz1 : c.size = 1 := by omega
      have hdep_le : c.program.depths gclf ≤ 1 := by
        rw [c.program.depths_eq_depth_lines gclf, ← Line.depthWith_one, Line.depthWith_eq_sup,
          Pi.one_apply]
        have hsup0 : (Finset.univ.sup fun a =>
            c.program.wireDepths ((c.program.lines gclf).wires a)) = 0 := by
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ => ?_)
          cases hw : (c.program.lines gclf).wires a with
          | input _ => rfl
          | gate j =>
            have hjlt := c.program.lt_of_lines_wires_eq_gate gclf a j hw
            omega
        rw [hsup0]; norm_num
      have hpos := c.program.depths_pos gclf
      omega
    omega
  have hrank : (circuitCommMatrix c).rank = 512 := by
    rw [circuitCommMatrix_eq_of_computes hcc, rank_cd 9]; norm_num
  exact ⟨c, hout, hge2, by simpa using hcs, hcd, hce,
    (by simpa using hcw : HasSimpleIntWeightsLe c.program 1).toHasIntWeightsLe, hcc, hrank⟩

end Papers.arxiv_2107_00223
