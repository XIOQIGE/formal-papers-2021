module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13615.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Concave Power-Sum Lower Bound and Iterative Column-Peeling Decomposition

This module formalizes two structural ingredients from Gal Yehuda and Amir Yehudayoff,
*A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`), Section 3:

1. **Concave power-sum lower bound**: `sum_rpow_ge_of_sum_ge`, proving that for `λ ∈ (0, 1]`,
   `A > 0`, any `B ∈ ℝ`, and `ξ_1, ..., ξ_m ∈ [0, A]` with `∑_t ξ_t ≥ B`,
   `∑_t ξ_t^λ ≥ (B / (2 A)) A^λ`.
2. **Iterative column-peeling decomposition**: `exists_column_peeling_decomp_on` (for arbitrary
   submatrices `R × C` with `|R| ≤ n^{0.52}`) and `exists_column_peeling_decomp` (for full
   `k × n` matrices with `k ≤ n^{0.52}`), partitioning rows into `(L₁, L₂)` and columns into
   `(M₁, M₂)` with `|M₂| ≤ n^{0.7171}` such that every column `j ∈ M₁` has normalized `L₁`-column
   mass `< n^{-0.196}` and every row `i ∈ L₂` has `scaleCount n` scales whose smallest scale
   contains `M₁`.

## Main declarations

- `Papers.arxiv_2105_13615.sum_rpow_ge_of_sum_ge`
- `Papers.arxiv_2105_13615.exists_column_peeling_decomp_on`
- `Papers.arxiv_2105_13615.exists_column_peeling_decomp`

## Source correspondence

- `main.tex`:
  - Section 3 (`Lemma 12`, ``, ``, lines 539–600):
    `exists_column_peeling_decomp_on`, `exists_column_peeling_decomp`.
  - Section 3 (`Claim 14`, lines 705–720): `sum_rpow_ge_of_sum_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open Filter ProbabilityTheory Real
open scoped BigOperators Finset Topology

/-! ### 1. Concave power-sum lower bound -/

section PowerSum

/-- For `lam ∈ (0, 1]`, `0 < A`, any `B : ℝ`, and `ξ : Fin m → ℝ` satisfying `0 ≤ ξ t ≤ A` for
every `t` and `B ≤ ∑ t, ξ t`, we have `(B / (2 * A)) * A ^ lam ≤ ∑ t, (ξ t) ^ lam`. -/
theorem sum_rpow_ge_of_sum_ge {m : ℕ} {lam A B : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hA : 0 < A)
    {ξ : Fin m → ℝ} (hξ0 : ∀ t, 0 ≤ ξ t) (hξA : ∀ t, ξ t ≤ A)
    (hsum : B ≤ ∑ t : Fin m, ξ t) :
    (B / (2 * A)) * A ^ lam ≤ ∑ t : Fin m, (ξ t) ^ lam := by
  have hAlam_pos : 0 < A ^ lam := Real.rpow_pos_of_pos hA lam
  by_cases hB : 0 ≤ B
  · have hterm : ∀ t : Fin m, (A ^ lam / A) * ξ t ≤ (ξ t) ^ lam := fun t ↦ by
      have hrpow : ξ t / A ≤ (ξ t / A) ^ lam := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg (hξ0 t) hA.le) ((div_le_one hA).mpr (hξA t)) hlam0.le hlam1
      rw [Real.div_rpow (hξ0 t) hA.le] at hrpow
      have hmul := mul_le_mul_of_nonneg_right hrpow hAlam_pos.le
      linarith [show (ξ t / A) * A ^ lam = (A ^ lam / A) * ξ t by ring,
        div_mul_cancel₀ ((ξ t) ^ lam) hAlam_pos.ne']
    have hsum_le : (B / A) * A ^ lam ≤ ∑ t : Fin m, (ξ t) ^ lam := by
      have h1 : (A ^ lam / A) * ∑ t : Fin m, ξ t ≤ ∑ t : Fin m, (ξ t) ^ lam := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hterm t
      have h2 : (B / A) * A ^ lam ≤ (A ^ lam / A) * ∑ t : Fin m, ξ t := by
        rw [show (B / A) * A ^ lam = (A ^ lam / A) * B by ring]
        exact mul_le_mul_of_nonneg_left hsum (div_nonneg hAlam_pos.le hA.le)
      exact h2.trans h1
    have hhalf : B / (2 * A) ≤ B / A := by
      rw [show B / (2 * A) = (B / A) / 2 by ring]; exact half_le_self (div_nonneg hB hA.le)
    exact (mul_le_mul_of_nonneg_right hhalf hAlam_pos.le).trans hsum_le
  · push Not at hB
    exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hB.le (by positivity)) hAlam_pos.le).trans
      (Finset.sum_nonneg fun t _ ↦ Real.rpow_nonneg (hξ0 t) lam)

end PowerSum

/-! ### 2. Iterative column-peeling decomposition -/

section ColumnPeeling

private noncomputable def peelTau : ℝ := 1 / (1 + ProbabilityTheory.yehudaC1 ^ 2)

private lemma peelTau_pos : 0 < peelTau := one_div_pos.mpr (by positivity)

private lemma peelTau_lt_one : peelTau < 1 := by
  rw [peelTau, div_lt_one (by positivity)]; linarith [sq_pos_of_pos yehudaC1_pos]

private lemma one_sub_peelTau : 1 - peelTau = ProbabilityTheory.yehudaC1 ^ 2 * peelTau := by
  rw [peelTau]
  have hne : (1 + ProbabilityTheory.yehudaC1 ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hne]; ring

private structure PeelState (k n : ℕ) where
  (L₁ L₂ : Finset (Fin k))
  (M₁ M₂ : Finset (Fin n))
  drops : Fin k → ℕ
  scale : Fin k → ℝ
  winStart : Fin k → Finset (Fin n)
  buckets : Fin k → ℕ → Finset (Fin n)
  totalMass : ℝ

private noncomputable def PeelState.rowCredit {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (st : PeelState k n) (i : Fin k) : ℝ :=
  if i ∈ st.L₁ then (st.drops i : ℝ) + (1 - st.scale i ^ 2 * ∑ j ∈ st.M₁, V i j ^ 2)
  else (scaleCount n : ℝ)

private def PeelState.Inv {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) (st : PeelState k n) : Prop :=
  Disjoint st.L₁ st.L₂ ∧ st.L₁ ∪ st.L₂ = R ∧ Disjoint st.M₁ st.M₂ ∧ st.M₁ ∪ st.M₂ = C ∧
  (∀ i, 0 < st.scale i) ∧ (∀ i ∈ st.L₁, st.drops i < scaleCount n) ∧
  (∀ i ∈ st.L₁, st.winStart i ⊆ C ∧ st.M₁ ⊆ st.winStart i) ∧
  (∀ i ∈ st.L₁, ∀ r₁ r₂, r₁ < st.drops i → r₂ < st.drops i → r₁ ≠ r₂ →
    Disjoint (st.buckets i r₁) (st.buckets i r₂)) ∧
  (∀ i ∈ st.L₁, ∀ r < st.drops i, Disjoint (st.buckets i r) (st.winStart i)) ∧
  (∀ i ∈ st.L₁, (Finset.range (st.drops i)).biUnion (st.buckets i) ∪ st.winStart i = C) ∧
  (∀ i ∈ st.L₁, ∀ r < st.drops i,
    ProbabilityTheory.yehudaC1 ^ 2 *
        (∑ j ∈ C \ (Finset.range (r + 1)).biUnion (st.buckets i), V i j ^ 2) ≤
      ∑ j ∈ st.buckets i r, V i j ^ 2) ∧
  (∀ i ∈ st.L₁, (∑ j ∈ st.winStart i, V i j ^ 2 = 0) ∨
    st.scale i ^ 2 * (∑ j ∈ st.winStart i, V i j ^ 2) = 1) ∧
  (∀ i ∈ st.L₁, (∑ j ∈ st.M₁, V i j ^ 2 = 0) ∨
    peelTau ≤ st.scale i ^ 2 * (∑ j ∈ st.M₁, V i j ^ 2)) ∧
  (∀ i ∈ st.L₂, ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset C),
    ProbabilityTheory.HasScalesPartition (fun j : C ↦ V i j.1) P ∧
    ∀ j ∈ st.M₁, ∃ hj : j ∈ C,
      (⟨j, hj⟩ : C) ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) ∧
  (st.M₂.card : ℝ) * (n : ℝ) ^ (-(1961 : ℝ) / 10000) ≤ st.totalMass ∧
  st.totalMass ≤ ∑ i ∈ R, st.rowCredit V i

private noncomputable def initPeelState {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) : PeelState k n :=
  { L₁ := R, L₂ := ∅, M₁ := C, M₂ := ∅, drops := fun _ ↦ 0,
    scale := fun i ↦ if ∑ j ∈ C, V i j ^ 2 = 0 then 1 else 1 / Real.sqrt (∑ j ∈ C, V i j ^ 2),
    winStart := fun _ ↦ C, buckets := fun _ _ ↦ ∅, totalMass := 0 }

private lemma initPeelState_inv {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) (hn : 1000 ≤ n) :
    (initPeelState V R C).Inv V R C := by
  have hS : 1 ≤ scaleCount n := one_le_scaleCount hn
  have hnorm0 : ∀ i, ∑ j ∈ C, V i j ^ 2 ≠ 0 →
      (initPeelState V R C).scale i ^ 2 * ∑ j ∈ C, V i j ^ 2 = 1 := fun i h0 ↦ by
    dsimp [initPeelState]; simp only [h0, ↓reduceIte]
    rw [div_pow, one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_div_mul_cancel h0]
  refine ⟨Finset.disjoint_empty_right R, Finset.union_empty R, Finset.disjoint_empty_right C,
    Finset.union_empty C, ?_, fun _ _ ↦ hS, fun _ _ ↦ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩,
    fun _ _ _ _ hr1 ↦ by simp [initPeelState] at hr1,
    fun _ _ _ hr ↦ by simp [initPeelState] at hr, fun _ _ ↦ by simp [initPeelState],
    fun _ _ _ hr ↦ by simp [initPeelState] at hr, ?_, ?_,
    fun _ hi ↦ by simp [initPeelState] at hi, by simp [initPeelState], ?_⟩
  · intro i; dsimp [initPeelState]; split_ifs with h0
    · exact zero_lt_one
    · exact one_div_pos.mpr (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)))
  · exact fun i _ ↦ if h0 : ∑ j ∈ C, V i j ^ 2 = 0 then Or.inl h0 else Or.inr (hnorm0 i h0)
  · exact fun i _ ↦ if h0 : ∑ j ∈ C, V i j ^ 2 = 0 then Or.inl h0
      else Or.inr ((hnorm0 i h0).symm ▸ peelTau_lt_one.le)
  · dsimp [initPeelState, PeelState.rowCredit]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    simp only [hi, ↓reduceIte, Nat.cast_zero, zero_add]
    by_cases h0 : ∑ j ∈ C, V i j ^ 2 = 0
    · simp [h0]
    · have h1 := hnorm0 i h0; dsimp [initPeelState] at h1; linarith

private lemma build_scales_on_escape {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (C : Finset (Fin n)) (st : PeelState k n) (i : Fin k)
    (hS : 0 < scaleCount n) (hdrops : st.drops i = scaleCount n - 1)
    (hwin_sub : st.winStart i ⊆ C)
    (hdisj_b : ∀ r₁ r₂, r₁ < st.drops i → r₂ < st.drops i → r₁ ≠ r₂ →
      Disjoint (st.buckets i r₁) (st.buckets i r₂))
    (hdisj_w : ∀ r < st.drops i, Disjoint (st.buckets i r) (st.winStart i))
    (hunion : (Finset.range (st.drops i)).biUnion (st.buckets i) ∪ st.winStart i = C)
    (hdecay : ∀ r < st.drops i,
      ProbabilityTheory.yehudaC1 ^ 2 *
          (∑ j ∈ C \ (Finset.range (r + 1)).biUnion (st.buckets i), V i j ^ 2) ≤
        ∑ j ∈ st.buckets i r, V i j ^ 2)
    {M₁' : Finset (Fin n)} (hM₁'_sub : M₁' ⊆ st.winStart i) :
    ∃ P : Fin (scaleCount n) → Finset C,
      ProbabilityTheory.HasScalesPartition (fun j : C ↦ V i j.1) P ∧
      ∀ j ∈ M₁', ∃ hj : j ∈ C,
        (⟨j, hj⟩ : C) ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩ := by
  classical
  let S := scaleCount n
  let raw : Fin S → Finset (Fin n) := fun r ↦
    if r.1 < S - 1 then st.buckets i r.1 else st.winStart i
  let P : Fin S → Finset C := fun r ↦ (raw r).subtype (· ∈ C)
  have hsum_raw : ∀ r : Fin S, ∑ x ∈ P r, V i x.1 ^ 2 = ∑ j ∈ raw r, V i j ^ 2 := fun r ↦ by
    have hsub : raw r ⊆ C := by
      dsimp [raw]; split_ifs with hr
      · rw [← hunion]
        exact (Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))).trans
          Finset.subset_union_left
      · exact hwin_sub
    exact Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, hsub hj⟩, Finset.mem_subtype.mpr hj, rfl⟩) (fun _ _ ↦ rfl)
  refine ⟨P, (ProbabilityTheory.hasScalesPartition_iff _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r₁ r₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 : x.1 ∈ raw r₁ := Finset.mem_subtype.mp hx1
    have h2 : x.1 ∈ raw r₂ := Finset.mem_subtype.mp hx2
    have hvalne : r₁.1 ≠ r₂.1 := fun hv ↦ hne (Fin.ext hv)
    dsimp [raw] at h1 h2; split_ifs at h1 h2 with hr1 hr2
    · exact Finset.disjoint_left.mp (hdisj_b r₁.1 r₂.1 (by omega) (by omega) hvalne) h1 h2
    · exact Finset.disjoint_left.mp (hdisj_w r₁.1 (by omega)) h1 h2
    · exact Finset.disjoint_left.mp (hdisj_w r₂.1 (by omega)) h2 h1
    · omega
  · intro x
    have hxC : x.1 ∈ (Finset.range (st.drops i)).biUnion (st.buckets i) ∪ st.winStart i :=
      hunion.symm ▸ x.2
    rcases Finset.mem_union.mp hxC with hbi | hw
    · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hbi
      rw [Finset.mem_range] at hr
      refine ⟨⟨r, by omega⟩, Finset.mem_subtype.mpr ?_⟩
      dsimp [raw]; simp [show r < S - 1 by omega, hxr]
    · refine ⟨⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, Finset.mem_subtype.mpr ?_⟩
      dsimp [raw]; simp [hw]
  · intro s hs
    rw [hsum_raw ⟨s + 1, hs⟩, hsum_raw ⟨s, Nat.lt_of_succ_lt hs⟩]
    have hs_lt : s < S - 1 := by omega
    have hraw_s : raw ⟨s, Nat.lt_of_succ_lt hs⟩ = st.buckets i s := by
      dsimp [raw]; simp [hs_lt]
    have hraw_s1_sub : raw ⟨s + 1, hs⟩ ⊆
        C \ (Finset.range (s + 1)).biUnion (st.buckets i) := by
      rw [Finset.subset_sdiff]
      refine ⟨?_, ?_⟩
      · dsimp [raw]; split_ifs with hs1
        · rw [← hunion]
          exact (Finset.subset_biUnion_of_mem _ (Finset.mem_range.mpr (by omega))).trans
            Finset.subset_union_left
        · exact hwin_sub
      · rw [Finset.disjoint_biUnion_right]; intro r hr
        rw [Finset.mem_range] at hr; dsimp [raw]; split_ifs with hs1
        · exact hdisj_b _ _ (by omega) (by omega) (by omega)
        · exact (hdisj_w _ (by omega)).symm
    have hsum_mono : ∑ j ∈ raw ⟨s + 1, hs⟩, V i j ^ 2 ≤
        ∑ j ∈ C \ (Finset.range (s + 1)).biUnion (st.buckets i), V i j ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hraw_s1_sub fun _ _ _ ↦ sq_nonneg _
    have hdec := hdecay s (by omega)
    rw [hraw_s]
    have hsq_ineq : (ProbabilityTheory.yehudaC1 *
        Real.sqrt (∑ j ∈ raw ⟨s + 1, hs⟩, V i j ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ j ∈ st.buckets i s, V i j ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hsum_mono (sq_nonneg _)).trans hdec
    nlinarith [yehudaC1_pos,
      Real.sqrt_nonneg (∑ j ∈ raw ⟨s + 1, hs⟩, V i j ^ 2),
      Real.sqrt_nonneg (∑ j ∈ st.buckets i s, V i j ^ 2)]
  · intro j hjM₁'
    have hjw : j ∈ st.winStart i := hM₁'_sub hjM₁'
    refine ⟨hwin_sub hjw, Finset.mem_subtype.mpr ?_⟩
    change j ∈ if S - 1 < S - 1 then st.buckets i (S - 1) else st.winStart i
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _))]
    exact hjw

private noncomputable def stepPeelState {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (st : PeelState k n) (j : Fin n)
    [DecidablePred (fun i ↦ i ∈ st.L₁ ∧
      0 < st.scale i ^ 2 * ∑ j' ∈ st.M₁.erase j, V i j' ^ 2 ∧
      st.scale i ^ 2 * ∑ j' ∈ st.M₁.erase j, V i j' ^ 2 < peelTau)] :
    PeelState k n :=
  let M₁' := st.M₁.erase j
  let m' : Fin k → ℝ := fun i ↦ st.scale i ^ 2 * ∑ j' ∈ M₁', V i j' ^ 2
  let isDrop : Fin k → Prop := fun i ↦ i ∈ st.L₁ ∧ 0 < m' i ∧ m' i < peelTau
  let isEscaped : Fin k → Prop := fun i ↦ isDrop i ∧ st.drops i + 1 = scaleCount n
  { L₁ := st.L₁.filter (fun i ↦ ¬ isEscaped i)
    L₂ := st.L₂ ∪ st.L₁.filter isEscaped
    M₁ := M₁'
    M₂ := insert j st.M₂
    drops := fun i ↦ if isDrop i then st.drops i + 1 else st.drops i
    scale := fun i ↦ if isDrop i then st.scale i / Real.sqrt (m' i) else st.scale i
    winStart := fun i ↦ if isDrop i then M₁' else st.winStart i
    buckets := fun i r ↦
      if isDrop i ∧ r = st.drops i then st.winStart i \ M₁' else st.buckets i r
    totalMass := st.totalMass + ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 }

private lemma stepPeelState_inv {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) (st : PeelState k n)
    (hinv : st.Inv V R C) {j : Fin n} (hjM₁ : j ∈ st.M₁)
    (hjge : (n : ℝ) ^ (-(1961 : ℝ) / 10000) ≤ ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2) :
    (stepPeelState V st j).Inv V R C := by
  classical
  obtain ⟨hL_disj, hL_union, hM_disj, hM_union, hscale_pos, hdrops_lt, hwin_sub,
    hbuck_disj, hbuck_disj_w, hbuck_union, hbuck_decay, hwin_norm, _,
    hL₂_scales, hmass_lb, hmass_ub⟩ := hinv
  let M₁' := st.M₁.erase j
  let m' : Fin k → ℝ := fun i ↦ st.scale i ^ 2 * ∑ j' ∈ M₁', V i j' ^ 2
  let isDrop : Fin k → Prop := fun i ↦ i ∈ st.L₁ ∧ 0 < m' i ∧ m' i < peelTau
  let isEscaped : Fin k → Prop := fun i ↦ isDrop i ∧ st.drops i + 1 = scaleCount n
  have hM₁'_sub_M₁ : M₁' ⊆ st.M₁ := Finset.erase_subset j st.M₁
  have hM'_disj : Disjoint M₁' (insert j st.M₂) :=
    Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase j st.M₁, hM_disj.mono_left hM₁'_sub_M₁⟩
  have hM'_union : M₁' ∪ insert j st.M₂ = C := by
    rw [← hM_union]; ext x
    by_cases hxj : x = j
    · subst hxj; simp [hjM₁]
    · simp [M₁', hxj]
  have hL'_disj : Disjoint (st.L₁.filter (fun i ↦ ¬ isEscaped i))
      (st.L₂ ∪ st.L₁.filter isEscaped) :=
    Finset.disjoint_union_right.mpr ⟨hL_disj.mono_left (Finset.filter_subset _ _),
      Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
        (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2⟩
  have hL'_union :
      st.L₁.filter (fun i ↦ ¬ isEscaped i) ∪ (st.L₂ ∪ st.L₁.filter isEscaped) = R := by
    rw [← hL_union]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases he : isEscaped x <;> tauto
  have hdrops_pos : ∀ {i}, isDrop i → (stepPeelState V st j).drops i = st.drops i + 1 :=
    fun hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd hd h
  have hdrops_neg : ∀ {i}, ¬ isDrop i → (stepPeelState V st j).drops i = st.drops i :=
    fun hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hd
  have hscale_pos' : ∀ {i}, isDrop i →
      (stepPeelState V st j).scale i = st.scale i / Real.sqrt (m' i) :=
    fun hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd hd h
  have hscale_neg' : ∀ {i}, ¬ isDrop i → (stepPeelState V st j).scale i = st.scale i :=
    fun hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hd
  have hwin_pos' : ∀ {i}, isDrop i → (stepPeelState V st j).winStart i = M₁' :=
    fun hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd hd h
  have hwin_neg' : ∀ {i}, ¬ isDrop i → (stepPeelState V st j).winStart i = st.winStart i :=
    fun hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hd
  have hbuck_pos_eq : ∀ {i}, isDrop i →
      (stepPeelState V st j).buckets i (st.drops i) = st.winStart i \ M₁' :=
    fun hd ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hd, rfl⟩ h
  have hbuck_pos_ne : ∀ {i r}, isDrop i → r ≠ st.drops i →
      (stepPeelState V st j).buckets i r = st.buckets i r :=
    fun hd hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 hr
  have hbuck_neg' : ∀ {i r}, ¬ isDrop i →
      (stepPeelState V st j).buckets i r = st.buckets i r :=
    fun hd ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hd
  refine ⟨hL'_disj, hL'_union, hM'_disj, hM'_union, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i
    by_cases hd : isDrop i
    · rw [hscale_pos' hd]; exact div_pos (hscale_pos i) (Real.sqrt_pos.mpr hd.2.1)
    · rw [hscale_neg' hd]; exact hscale_pos i
  · intro i hi
    obtain ⟨hiL₁, hnotEsc⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hdrops_pos hd]
      have hlt := hdrops_lt i hiL₁
      have hne : st.drops i + 1 ≠ scaleCount n := fun heq ↦ hnotEsc ⟨hd, heq⟩
      omega
    · rw [hdrops_neg hd]; exact hdrops_lt i hiL₁
  · intro i hi
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hwin_pos' hd]
      exact ⟨hM₁'_sub_M₁.trans ((hwin_sub i hiL₁).2.trans (hwin_sub i hiL₁).1),
        Finset.Subset.rfl⟩
    · rw [hwin_neg' hd]
      exact ⟨(hwin_sub i hiL₁).1, hM₁'_sub_M₁.trans (hwin_sub i hiL₁).2⟩
  · intro i hi r₁ r₂ hr₁ hr₂ hne
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hdrops_pos hd] at hr₁ hr₂
      by_cases h1 : r₁ = st.drops i <;> by_cases h2 : r₂ = st.drops i
      · omega
      · subst h1; rw [hbuck_pos_eq hd, hbuck_pos_ne hd h2]
        exact (hbuck_disj_w i hiL₁ r₂ (by omega)).symm.mono_left Finset.sdiff_subset
      · subst h2; rw [hbuck_pos_ne hd h1, hbuck_pos_eq hd]
        exact (hbuck_disj_w i hiL₁ r₁ (by omega)).mono_right Finset.sdiff_subset
      · rw [hbuck_pos_ne hd h1, hbuck_pos_ne hd h2]
        exact hbuck_disj i hiL₁ r₁ r₂ (by omega) (by omega) hne
    · rw [hdrops_neg hd] at hr₁ hr₂
      rw [hbuck_neg' hd, hbuck_neg' hd]
      exact hbuck_disj i hiL₁ r₁ r₂ hr₁ hr₂ hne
  · intro i hi r hr
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hdrops_pos hd] at hr; rw [hwin_pos' hd]
      by_cases h1 : r = st.drops i
      · subst h1; rw [hbuck_pos_eq hd]; exact Finset.sdiff_disjoint
      · rw [hbuck_pos_ne hd h1]
        exact (hbuck_disj_w i hiL₁ r (by omega)).mono_right
          (hM₁'_sub_M₁.trans (hwin_sub i hiL₁).2)
    · rw [hdrops_neg hd] at hr
      rw [hbuck_neg' hd, hwin_neg' hd]; exact hbuck_disj_w i hiL₁ r hr
  · intro i hi
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hdrops_pos hd, hwin_pos' hd, Finset.range_add_one, Finset.biUnion_insert,
        hbuck_pos_eq hd]
      have hprev : (Finset.range (st.drops i)).biUnion
          (fun r ↦ (stepPeelState V st j).buckets i r) =
          (Finset.range (st.drops i)).biUnion (st.buckets i) :=
        Finset.biUnion_congr rfl fun r hr ↦
          hbuck_pos_ne hd (Nat.ne_of_lt (Finset.mem_range.mp hr))
      rw [hprev, Finset.union_comm (st.winStart i \ M₁'), Finset.union_assoc,
        Finset.sdiff_union_of_subset (hM₁'_sub_M₁.trans (hwin_sub i hiL₁).2)]
      exact hbuck_union i hiL₁
    · rw [hdrops_neg hd, hwin_neg' hd]
      have hprev : (Finset.range (st.drops i)).biUnion
          (fun r ↦ (stepPeelState V st j).buckets i r) =
          (Finset.range (st.drops i)).biUnion (st.buckets i) :=
        Finset.biUnion_congr rfl fun _ _ ↦ hbuck_neg' hd
      rw [hprev]; exact hbuck_union i hiL₁
  · intro i hi r hr
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · rw [hdrops_pos hd] at hr
      have hM₁'_sub_w : M₁' ⊆ st.winStart i := hM₁'_sub_M₁.trans (hwin_sub i hiL₁).2
      by_cases hrd : r = st.drops i
      · subst hrd
        have hprev : (Finset.range (st.drops i + 1)).biUnion
            (fun r' ↦ (stepPeelState V st j).buckets i r') =
            (Finset.range (st.drops i)).biUnion (st.buckets i) ∪ (st.winStart i \ M₁') := by
          rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, hbuck_pos_eq hd]
          congr 1
          exact Finset.biUnion_congr rfl fun r' hr' ↦
            hbuck_pos_ne hd (Nat.ne_of_lt (Finset.mem_range.mp hr'))
        have hsdiff_eq : C \ ((Finset.range (st.drops i)).biUnion (st.buckets i) ∪
            (st.winStart i \ M₁')) = M₁' := by
          rw [← hbuck_union i hiL₁]; ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
          refine ⟨fun ⟨hxall, hxnot⟩ ↦ ?_, fun hxm ↦ ⟨Or.inr (hM₁'_sub_w hxm), ?_⟩⟩
          · rcases hxall with ⟨r', hr', hxr'⟩ | hxw
            · exact False.elim (hxnot (Or.inl ⟨r', hr', hxr'⟩))
            · exact Classical.byContradiction fun hxm ↦ hxnot (Or.inr ⟨hxw, hxm⟩)
          · rintro (⟨r', hr', hxr'⟩ | ⟨_, hxm'⟩)
            · exact Finset.disjoint_left.mp (hbuck_disj_w i hiL₁ r' hr') hxr' (hM₁'_sub_w hxm)
            · exact hxm' hxm
        rw [hprev, hsdiff_eq, hbuck_pos_eq hd]
        have hw_pos : 0 < ∑ j' ∈ st.winStart i, V i j' ^ 2 :=
          lt_of_lt_of_le (pos_of_mul_pos_right hd.2.1 (sq_nonneg _))
            (Finset.sum_le_sum_of_subset_of_nonneg hM₁'_sub_w fun _ _ _ ↦ sq_nonneg _)
        have hwnorm1 : st.scale i ^ 2 * ∑ j' ∈ st.winStart i, V i j' ^ 2 = 1 :=
          (hwin_norm i hiL₁).resolve_left hw_pos.ne'
        have hsplit : ∑ j' ∈ st.winStart i, V i j' ^ 2 =
            (∑ j' ∈ st.winStart i \ M₁', V i j' ^ 2) + ∑ j' ∈ M₁', V i j' ^ 2 :=
          (Finset.sum_sdiff hM₁'_sub_w).symm
        have hdiff_mass :
            st.scale i ^ 2 * ∑ j' ∈ st.winStart i \ M₁', V i j' ^ 2 = 1 - m' i := by
          dsimp [m']
          linarith [show st.scale i ^ 2 * ∑ j' ∈ st.winStart i, V i j' ^ 2 =
            st.scale i ^ 2 * ∑ j' ∈ st.winStart i \ M₁', V i j' ^ 2 +
              st.scale i ^ 2 * ∑ j' ∈ M₁', V i j' ^ 2 by rw [hsplit, mul_add]]
        have hineq_scaled : st.scale i ^ 2 * (ProbabilityTheory.yehudaC1 ^ 2 *
            ∑ j' ∈ M₁', V i j' ^ 2) ≤
            st.scale i ^ 2 * ∑ j' ∈ st.winStart i \ M₁', V i j' ^ 2 := by
          rw [show st.scale i ^ 2 * (ProbabilityTheory.yehudaC1 ^ 2 * ∑ j' ∈ M₁', V i j' ^ 2) =
              ProbabilityTheory.yehudaC1 ^ 2 * m' i by dsimp [m']; ring, hdiff_mass]
          have hc1 := mul_le_mul_of_nonneg_left hd.2.2.le
            (sq_nonneg ProbabilityTheory.yehudaC1)
          linarith [one_sub_peelTau, hd.2.2]
        exact le_of_mul_le_mul_left hineq_scaled (sq_pos_of_pos (hscale_pos i))
      · have hprev : (Finset.range (r + 1)).biUnion
            (fun r' ↦ (stepPeelState V st j).buckets i r') =
            (Finset.range (r + 1)).biUnion (st.buckets i) :=
          Finset.biUnion_congr rfl fun r' hr' ↦
            hbuck_pos_ne hd (by have := Finset.mem_range.mp hr'; omega)
        rw [hprev, hbuck_pos_ne hd hrd]; exact hbuck_decay i hiL₁ r (by omega)
    · rw [hdrops_neg hd] at hr
      have hprev : (Finset.range (r + 1)).biUnion
          (fun r' ↦ (stepPeelState V st j).buckets i r') =
          (Finset.range (r + 1)).biUnion (st.buckets i) :=
        Finset.biUnion_congr rfl fun _ _ ↦ hbuck_neg' hd
      rw [hprev, hbuck_neg' hd]; exact hbuck_decay i hiL₁ r hr
  · intro i hi
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · right
      rw [hwin_pos' hd, hscale_pos' hd, div_pow, Real.sq_sqrt hd.2.1.le,
        show (st.scale i ^ 2 / m' i) * ∑ j' ∈ M₁', V i j' ^ 2 = m' i / m' i by dsimp [m']; ring,
        div_self hd.2.1.ne']
    · rw [hwin_neg' hd, hscale_neg' hd]; exact hwin_norm i hiL₁
  · intro i hi
    obtain ⟨hiL₁, _⟩ := Finset.mem_filter.mp hi
    by_cases hd : isDrop i
    · right
      rw [hscale_pos' hd, div_pow, Real.sq_sqrt hd.2.1.le]
      change peelTau ≤ (st.scale i ^ 2 / m' i) * ∑ j' ∈ M₁', V i j' ^ 2
      rw [show (st.scale i ^ 2 / m' i) * ∑ j' ∈ M₁', V i j' ^ 2 = m' i / m' i by dsimp [m']; ring,
        div_self hd.2.1.ne']
      exact peelTau_lt_one.le
    · rw [hscale_neg' hd]
      change (∑ j' ∈ M₁', V i j' ^ 2 = 0) ∨ peelTau ≤ m' i
      by_cases hsum0 : ∑ j' ∈ M₁', V i j' ^ 2 = 0
      · exact Or.inl hsum0
      · right
        have hm'pos : 0 < m' i := mul_pos (sq_pos_of_pos (hscale_pos i))
          (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum0))
        by_contra hlt; push Not at hlt; exact hd ⟨hiL₁, hm'pos, hlt⟩
  · intro i hi
    dsimp [stepPeelState] at hi ⊢
    rcases Finset.mem_union.mp hi with hiL₂ | hfilt
    · obtain ⟨hS, P, hP, hsub⟩ := hL₂_scales i hiL₂
      exact ⟨hS, P, hP, fun j' hj' ↦ hsub j' (hM₁'_sub_M₁ hj')⟩
    · obtain ⟨hiL₁, hesc⟩ := Finset.mem_filter.mp hfilt
      have hS : 0 < scaleCount n := lt_of_le_of_lt (Nat.zero_le _) (hdrops_lt i hiL₁)
      obtain ⟨P, hP, hsub⟩ := build_scales_on_escape V C st i hS (by omega)
        (hwin_sub i hiL₁).1 (hbuck_disj i hiL₁) (hbuck_disj_w i hiL₁)
        (hbuck_union i hiL₁) (hbuck_decay i hiL₁) (hM₁'_sub_M₁.trans (hwin_sub i hiL₁).2)
      exact ⟨hS, P, hP, hsub⟩
  · dsimp [stepPeelState]
    have hjnot : j ∉ st.M₂ := Finset.disjoint_left.mp hM_disj hjM₁
    rw [Finset.card_insert_of_notMem hjnot, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
  · change st.totalMass + ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 ≤
      ∑ i ∈ R, (stepPeelState V st j).rowCredit V i
    have hL₁_sub_R : st.L₁ ⊆ R := by rw [← hL_union]; exact Finset.subset_union_left
    have hstep_sum : ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 ≤
        ∑ i ∈ R, ((stepPeelState V st j).rowCredit V i - st.rowCredit V i) := by
      rw [← Finset.sum_sdiff hL₁_sub_R]
      have hnonneg_rest : 0 ≤ ∑ i ∈ R \ st.L₁,
          ((stepPeelState V st j).rowCredit V i - st.rowCredit V i) :=
        Finset.sum_nonneg fun i hi ↦ by
          have hnotL₁ : i ∉ st.L₁ := (Finset.mem_sdiff.mp hi).2
          have hnotL₁' : i ∉ (stepPeelState V st j).L₁ := by
            change i ∉ st.L₁.filter (fun x ↦ ¬ isEscaped x); simp [hnotL₁]
          simp [PeelState.rowCredit, hnotL₁, hnotL₁']
      have hL₁_bound : ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 ≤
          ∑ i ∈ st.L₁, ((stepPeelState V st j).rowCredit V i - st.rowCredit V i) :=
        Finset.sum_le_sum fun i hiL₁ ↦ by
          have hmi_eq : st.scale i ^ 2 * ∑ j' ∈ st.M₁, V i j' ^ 2 =
              (st.scale i * V i j) ^ 2 + m' i := by
            dsimp [m']; rw [← Finset.add_sum_erase st.M₁ (fun j' ↦ V i j' ^ 2) hjM₁]; ring
          by_cases hd : isDrop i
          · by_cases hesc : isEscaped i
            · have hnotL₁' : i ∉ (stepPeelState V st j).L₁ := by
                change i ∉ st.L₁.filter (fun x ↦ ¬ isEscaped x); simp [hesc]
              have hS_eq : (scaleCount n : ℝ) = (st.drops i : ℝ) + 1 := by
                exact_mod_cast hesc.2.symm
              simp only [PeelState.rowCredit, hnotL₁', hiL₁, ↓reduceIte, hS_eq, hmi_eq]
              linarith [hd.2.1]
            · have hiL₁' : i ∈ (stepPeelState V st j).L₁ := Finset.mem_filter.mpr ⟨hiL₁, hesc⟩
              simp only [PeelState.rowCredit, hiL₁', hiL₁, ↓reduceIte]
              rw [hdrops_pos hd, hscale_pos' hd, div_pow, Real.sq_sqrt hd.2.1.le]
              have hmul : (st.scale i ^ 2 / m' i) * ∑ j' ∈ (stepPeelState V st j).M₁, V i j' ^ 2 =
                  m' i / m' i := by
                change (st.scale i ^ 2 / m' i) * ∑ j' ∈ M₁', V i j' ^ 2 = m' i / m' i
                dsimp [m']; ring
              rw [hmul, div_self hd.2.1.ne', Nat.cast_add, Nat.cast_one, hmi_eq]
              linarith [hd.2.1]
          · have hiL₁' : i ∈ (stepPeelState V st j).L₁ :=
              Finset.mem_filter.mpr ⟨hiL₁, fun h ↦ hd h.1⟩
            simp only [PeelState.rowCredit, hiL₁', hiL₁, ↓reduceIte]
            have hm'_eq : (stepPeelState V st j).scale i ^ 2 *
                ∑ j' ∈ (stepPeelState V st j).M₁, V i j' ^ 2 = m' i := by
              rw [hscale_neg' hd]; rfl
            rw [hdrops_neg hd, hm'_eq, hmi_eq]; linarith
      linarith
    rw [Finset.sum_sub_distrib] at hstep_sum; linarith

private lemma exists_terminal_peelState {k n : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) (hn : 1000 ≤ n) :
    ∃ st : PeelState k n, st.Inv V R C ∧
      ∀ j ∈ st.M₁, ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 < (n : ℝ) ^ (-(1961 : ℝ) / 10000) := by
  classical
  suffices h : ∀ m : ℕ, ∀ st : PeelState k n, st.M₁.card = m → st.Inv V R C →
      ∃ st' : PeelState k n, st'.Inv V R C ∧
        ∀ j ∈ st'.M₁,
          ∑ i ∈ st'.L₁, (st'.scale i * V i j) ^ 2 < (n : ℝ) ^ (-(1961 : ℝ) / 10000) from
    h _ (initPeelState V R C) rfl (initPeelState_inv V R C hn)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro st hcard hinv
    by_cases hdone : ∀ j ∈ st.M₁,
        ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 < (n : ℝ) ^ (-(1961 : ℝ) / 10000)
    · exact ⟨st, hinv, hdone⟩
    · push Not at hdone
      obtain ⟨j, hjM₁, hjge⟩ := hdone
      let st' := stepPeelState V st j
      exact ih st'.M₁.card (hcard ▸ Finset.card_erase_lt_of_mem hjM₁) st' rfl
        (stepPeelState_inv V R C st hinv hjM₁ hjge)

private lemma exists_peel_threshold :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (1 + ProbabilityTheory.yehudaC1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 10000) < 1 := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
    tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦
      (1 + ProbabilityTheory.yehudaC1 ^ 2) * (n : ℝ) ^ (-((1 : ℝ) / 10000))) atTop (𝓝 0) := by
    simpa using ht.const_mul (1 + ProbabilityTheory.yehudaC1 ^ 2)
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 + ProbabilityTheory.yehudaC1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 10000) < 1 := by
    filter_upwards [hmul.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    simpa [neg_div] using hn
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  exact ⟨max 1000 N₁, le_max_left _ _, fun n hn ↦ hN₁ n ((le_max_right _ _).trans hn)⟩

private lemma exists_column_peeling_decomp_of_tau {n k : ℕ} (V : Fin k → Fin n → ℝ)
    (R : Finset (Fin k)) (C : Finset (Fin n)) (hn : 1000 ≤ n)
    (hn_tau : (1 + ProbabilityTheory.yehudaC1 ^ 2) * (n : ℝ) ^ (-(1 : ℝ) / 10000) < 1)
    (hR : (R.card : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100)) :
    ∃ (L₁ L₂ : Finset (Fin k)) (M₁ M₂ : Finset (Fin n)),
      Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = R ∧ Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = C ∧
      (M₂.card : ℝ) ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) ∧
      (∀ j ∈ M₁, ∑ i ∈ L₁, (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
        else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) < (n : ℝ) ^ (-(196 : ℝ) / 1000)) ∧
      (∀ i ∈ L₂, HasManyScalesCube (fun j : C ↦ V i j.1) n ∧
        ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset C),
          ProbabilityTheory.HasScalesPartition (fun j : C ↦ V i j.1) P ∧
          ∀ (j : C), j.1 ∈ M₁ → j ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) := by
  obtain ⟨st, ⟨hL_disj, hL_union, hM_disj, hM_union, _, hdrops_lt, _, _, _, _, _, _,
    hM₁_norm, hL₂_scales, hmass_lb, hmass_ub⟩, hterm⟩ := exists_terminal_peelState V R C hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨st.L₁, st.L₂, st.M₁, st.M₂, hL_disj, hL_union, hM_disj, hM_union, ?_, ?_, ?_⟩
  · have hcredit_ub : ∀ i ∈ R, st.rowCredit V i ≤ (scaleCount n : ℝ) := fun i _ ↦ by
      dsimp [PeelState.rowCredit]; split_ifs with hiL₁
      · have h2 : ((st.drops i + 1 : ℕ) : ℝ) ≤ (scaleCount n : ℝ) :=
          Nat.cast_le.mpr (hdrops_lt i hiL₁)
        push_cast at h2
        linarith [mul_nonneg (sq_nonneg (st.scale i)) (Finset.sum_nonneg fun j (_ : j ∈ st.M₁) ↦
          sq_nonneg (V i j))]
      · exact le_rfl
    have htotal_ub : st.totalMass ≤ (n : ℝ) ^ ((521 : ℝ) / 1000) := by
      have h1 : ∑ i ∈ R, st.rowCredit V i ≤ (R.card : ℝ) * (scaleCount n : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hcredit_ub
      have h2 := mul_le_mul hR (scaleCount_cast_le n) (Nat.cast_nonneg _)
        (Real.rpow_nonneg hnpos.le _)
      have h3 : (n : ℝ) ^ ((52 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 1000) =
          (n : ℝ) ^ ((521 : ℝ) / 1000) := by rw [← Real.rpow_add hnpos]; norm_num
      linarith
    have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hnpos _)).mpr (hmass_lb.trans htotal_ub)
    rwa [show (n : ℝ) ^ ((521 : ℝ) / 1000) / (n : ℝ) ^ (-(1961 : ℝ) / 10000) =
      (n : ℝ) ^ ((7171 : ℝ) / 10000) by rw [← Real.rpow_sub hnpos]; norm_num] at hdiv
  · intro j hj
    have hrow_term : ∀ i ∈ st.L₁, (if ∑ j' ∈ st.M₁, V i j' ^ 2 = 0 then (0 : ℝ)
        else V i j ^ 2 / ∑ j' ∈ st.M₁, V i j' ^ 2) ≤
          (1 / peelTau) * (st.scale i * V i j) ^ 2 := fun i hiL₁ ↦ by
      split_ifs with h0
      · exact mul_nonneg (one_div_nonneg.mpr peelTau_pos.le) (sq_nonneg _)
      · have hspos : 0 < ∑ j' ∈ st.M₁, V i j' ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
        have hinv_le : 1 / ∑ j' ∈ st.M₁, V i j' ^ 2 ≤ (1 / peelTau) * st.scale i ^ 2 := by
          rw [div_le_iff₀ hspos, show (1 / peelTau) * st.scale i ^ 2 * ∑ j' ∈ st.M₁, V i j' ^ 2 =
            (st.scale i ^ 2 * ∑ j' ∈ st.M₁, V i j' ^ 2) / peelTau by ring,
            le_div_iff₀ peelTau_pos, one_mul]
          exact (hM₁_norm i hiL₁).resolve_left h0
        rw [div_eq_mul_one_div]
        have hmul := mul_le_mul_of_nonneg_left hinv_le (sq_nonneg (V i j))
        rwa [show V i j ^ 2 * ((1 / peelTau) * st.scale i ^ 2) =
          (1 / peelTau) * (st.scale i * V i j) ^ 2 by ring] at hmul
    have hsum_le : ∑ i ∈ st.L₁, (if ∑ j' ∈ st.M₁, V i j' ^ 2 = 0 then (0 : ℝ)
        else V i j ^ 2 / ∑ j' ∈ st.M₁, V i j' ^ 2) ≤
        (1 / peelTau) * ∑ i ∈ st.L₁, (st.scale i * V i j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hrow_term
    have hstrict := mul_lt_mul_of_pos_left (hterm j hj) (one_div_pos.mpr peelTau_pos)
    have hfinal : (1 / peelTau) * (n : ℝ) ^ (-(1961 : ℝ) / 10000) <
        (n : ℝ) ^ (-(196 : ℝ) / 1000) := by
      rw [show 1 / peelTau = 1 + ProbabilityTheory.yehudaC1 ^ 2 by rw [peelTau, one_div_one_div],
        show (n : ℝ) ^ (-(1961 : ℝ) / 10000) =
          (n : ℝ) ^ (-(1 : ℝ) / 10000) * (n : ℝ) ^ (-(196 : ℝ) / 1000) by
          rw [← Real.rpow_add hnpos]; norm_num, ← mul_assoc]
      nlinarith [Real.rpow_pos_of_pos hnpos (-(196 : ℝ) / 1000)]
    exact (hsum_le.trans_lt hstrict).trans hfinal
  · intro i hiL₂
    obtain ⟨hS, P, hP, hsub⟩ := hL₂_scales i hiL₂
    exact ⟨(hasManyScalesCube_iff _ _).mpr
      ((ProbabilityTheory.hasManyScales_iff _ _).mpr ⟨P, hP⟩), hS, P, hP,
      fun j hj ↦ (hsub j.1 hj).2⟩

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for every `n ≥ N₀`, every
matrix `V : Fin k → Fin n → ℝ`, every row subset `R ⊆ Fin k` with `|R| ≤ n^{0.52}`, and every
column subset `C ⊆ Fin n`, there exist partitions `R = L₁ ∪ L₂` and `C = M₁ ∪ M₂` with
`|M₂| ≤ n^{0.7171}` such that:
1. After normalizing the nonzero rows of `L₁` on `M₁` to unit `ℓ₂`-norm, every column `j ∈ M₁`
   has squared `ℓ₂`-norm `< n^{-0.196}` across `L₁`.
2. Every row `i ∈ L₂` restricted to `C` satisfies `HasManyScalesCube` and admits a
   `scaleCount n`-part scales partition whose smallest scale contains `M₁`. -/
theorem exists_column_peeling_decomp_on :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ (V : Fin k → Fin n → ℝ) (R : Finset (Fin k)) (C : Finset (Fin n)),
          (R.card : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) →
          ∃ (L₁ L₂ : Finset (Fin k)) (M₁ M₂ : Finset (Fin n)),
            Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = R ∧
            Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = C ∧
            (M₂.card : ℝ) ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) ∧
            (∀ j ∈ M₁,
              ∑ i ∈ L₁,
                (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
                 else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) <
                (n : ℝ) ^ (-(196 : ℝ) / 1000)) ∧
            (∀ i ∈ L₂, HasManyScalesCube (fun j : C ↦ V i j.1) n ∧
              ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset C),
                ProbabilityTheory.HasScalesPartition (fun j : C ↦ V i j.1) P ∧
                ∀ (j : C), j.1 ∈ M₁ →
                  j ∈ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_peel_threshold
  exact ⟨N₀, hN₀_ge, fun {n k} hn V R C hR ↦
    exists_column_peeling_decomp_of_tau V R C (hN₀_ge.trans hn) (hN₀ n hn) hR⟩

/-- There exists an explicit dimension threshold `N₀ ≥ 1000` such that for every `n ≥ N₀` and
every matrix `V : Fin k → Fin n → ℝ` with `k ≤ n^{0.52}`, there exist partitions
`Fin k = L₁ ∪ L₂` and `Fin n = M₁ ∪ M₂` with `|M₂| ≤ n^{0.7171}` such that:
1. After normalizing the nonzero rows of `L₁` on `M₁` to unit `ℓ₂`-norm, every column `j ∈ M₁`
   has squared `ℓ₂`-norm `< n^{-0.196}` across `L₁`.
2. Every row `i ∈ L₂` satisfies `HasManyScalesCube (V i) n` and admits a `scaleCount n`-part
   scales partition `P` of `Fin n` whose smallest scale contains `M₁`. -/
theorem exists_column_peeling_decomp :
    ∃ N₀ : ℕ, 1000 ≤ N₀ ∧
      ∀ {n k : ℕ}, N₀ ≤ n →
        ∀ (V : Fin k → Fin n → ℝ),
          (k : ℝ) ≤ (n : ℝ) ^ ((52 : ℝ) / 100) →
          ∃ (L₁ L₂ : Finset (Fin k)) (M₁ M₂ : Finset (Fin n)),
            Disjoint L₁ L₂ ∧ L₁ ∪ L₂ = Finset.univ ∧
            Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = Finset.univ ∧
            (M₂.card : ℝ) ≤ (n : ℝ) ^ ((7171 : ℝ) / 10000) ∧
            (∀ j ∈ M₁,
              ∑ i ∈ L₁,
                (if ∑ j' ∈ M₁, V i j' ^ 2 = 0 then (0 : ℝ)
                 else V i j ^ 2 / ∑ j' ∈ M₁, V i j' ^ 2) <
                (n : ℝ) ^ (-(196 : ℝ) / 1000)) ∧
            (∀ i ∈ L₂, HasManyScalesCube (V i) n ∧
              ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset (Fin n)),
                ProbabilityTheory.HasScalesPartition (V i) P ∧
                M₁ ⊆ P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩) := by
  obtain ⟨N₀, hN₀_ge, hpeel⟩ := exists_column_peeling_decomp_on
  refine ⟨N₀, hN₀_ge, fun {n k} hn V hk ↦ ?_⟩
  obtain ⟨L₁, L₂, M₁, M₂, hL_disj, hL_un, hM_disj, hM_un, hM₂_ub, hmass, hscales⟩ :=
    hpeel hn V Finset.univ Finset.univ (by simpa using hk)
  refine ⟨L₁, L₂, M₁, M₂, hL_disj, hL_un, hM_disj, hM_un, hM₂_ub, hmass, fun i hi ↦ ?_⟩
  obtain ⟨_, hS, P₀, hP₀, hsub⟩ := hscales i hi
  let e : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let P : Fin (scaleCount n) → Finset (Fin n) := fun r ↦ (P₀ r).map e.toEmbedding
  have hP : ProbabilityTheory.HasScalesPartition (V i) P := hP₀.equiv e
  refine ⟨(hasManyScalesCube_iff _ _).mpr
    ((ProbabilityTheory.hasManyScales_iff _ _).mpr ⟨P, hP⟩), hS, P, hP, fun j hj ↦ ?_⟩
  exact Finset.mem_map.mpr ⟨⟨j, Finset.mem_univ j⟩, hsub ⟨j, Finset.mem_univ j⟩ hj, rfl⟩

end ColumnPeeling

end Papers.arxiv_2105_13615
