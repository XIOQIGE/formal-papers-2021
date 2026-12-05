module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2101_04345.TwoDimSynthesis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Deficient MIMO 2-D ILC Synthesis Benchmark (`arXiv:2101.04345v1`)

This module formalizes Example 2 of Section VIII-B of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`, lines 1585–1605),
verifying uniform relative degree `r = 1`, rank-`1` `2 × 2` leading Markov parameter (neither full
row rank nor full column rank), sinusoidal 2-D trackability over `N = 100`, explicit column-space
decomposition, diagonal block gain `K₀ = diag(1.5, 0.73)`, symbolic closed-loop spectral radius
`0.96`, and asymptotic horizon output tracking under standard Lean axioms.

## Main declarations

- `ex2Sys`, `ex2Sys_markovParam_eq`, `ex2Sys_hasUniformRelativeDegree`,
  `ex2Sys_rank_markovParam_zero`.
- `ex2Ref`, `ex2Z`, `ex2H₁`, `ex2H₂`, `ex2F₁`, `ex2F₂`, `ex2ColumnSpaceDecomp`,
  `ex2Ref_isTrackable2D`, `ex2Ref_isTrackable2D_100`.
- `ex2K₀`, `ex2Kblk`, `ex2ClosedLoop`, `ex2ClosedLoop_apply`, `ex2ClosedLoop_isLowerTriangular`,
  `det_sub_ex2ClosedLoop`, `ex2ClosedLoop_spectralRadius`, `ex2ClosedLoop_spectralRadius_100`,
  `ex2Kblk_hasReducedGainCondition`, `ex2_tracksOverHorizon`, `ex2_tracksOverHorizon_100`.

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`), Section VIII-B, Example 2
  (lines 1585–1605).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology

section Example2

/-- Discrete-time MIMO system `(A, B, C)` with `3` states, `2` inputs, and `2` outputs whose
leading Markov parameter `G_0 = C B` has rank `1` (neither full row rank nor full column rank). -/
def ex2Sys : TwoDimSystem 3 2 2 where
  A := 1
  B := Matrix.of ![![1, -1], ![2, -2], ![0, 0]]
  C := Matrix.of ![![1, 0, 1], ![0, 1, -1]]

/-- Definitional unfolding of `ex2Sys`. -/
theorem ex2Sys_def :
    ex2Sys =
      { A := 1
        B := Matrix.of ![![1, -1], ![2, -2], ![0, 0]]
        C := Matrix.of ![![1, 0, 1], ![0, 1, -1]] } := by rfl

private def ex2G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![2, -2]]

private lemma ex2Sys_C_mul_B : ex2Sys.C * ex2Sys.B = ex2G₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex2Sys, ex2G₀, Matrix.mul_apply, Fin.sum_univ_three]

/-- Every Markov parameter `markovParam ex2Sys 1 i` for `r = 1` equals `[[1, -1], [2, -2]]`. -/
theorem ex2Sys_markovParam_eq (i : ℕ) :
    markovParam ex2Sys 1 i = Matrix.of ![![1, -1], ![2, -2]] := by
  rw [markovParam_apply, show ex2Sys.A = 1 from rfl, one_pow, Matrix.mul_one]
  exact ex2Sys_C_mul_B

/-- `ex2Sys` has uniform channel relative degree `r = 1`. -/
theorem ex2Sys_hasUniformRelativeDegree : HasUniformRelativeDegree ex2Sys 1 := by
  rw [hasUniformRelativeDegree_iff]
  refine ⟨le_rfl, fun _ _ hj ↦ by omega, fun i ↦ ?_⟩
  rw [Nat.sub_self, pow_zero, Matrix.mul_one, ex2Sys_C_mul_B]
  intro h0
  have h1 := congr_fun h0 0
  fin_cases i <;> simp [ex2G₀] at h1

/-- Rank-`1` property `(markovParam ex2Sys 1 0).rank = 1`: `G_0` is neither full row rank (`2`)
nor full column rank (`2`). -/
theorem ex2Sys_rank_markovParam_zero : (markovParam ex2Sys 1 0).rank = 1 := by
  have hpos : 0 < (markovParam ex2Sys 1 0).rank :=
    rank_markovParam_zero_pos ex2Sys_hasUniformRelativeDegree (by decide)
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun a _ ↦ (![1, 2] : Fin 2 → ℝ) a
  let R : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ b ↦ (![1, -1] : Fin 2 → ℝ) b
  have hfac : markovParam ex2Sys 1 0 = L * R := by
    rw [ex2Sys_markovParam_eq 0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [L, R, Matrix.mul_apply]
  have hL : L.rank ≤ 1 := (rank_le_card_width L).trans_eq (Fintype.card_fin 1)
  have hle : (markovParam ex2Sys 1 0).rank ≤ 1 := by
    rw [hfac]
    exact (rank_mul_le_left L R).trans hL
  omega

/-- Sinusoidal desired reference `y_d(t) = [sin(0.06 t), 2 sin(0.06 t)]ᵀ`. -/
noncomputable def ex2Ref (t : ℕ) : Fin 2 → ℝ :=
  ![Real.sin ((6 / 100 : ℝ) * t), 2 * Real.sin ((6 / 100 : ℝ) * t)]

/-- Unapplied definitional unfolding of `ex2Ref`. -/
theorem ex2Ref_def :
    ex2Ref = fun t : ℕ ↦ ![Real.sin ((6 / 100 : ℝ) * t), 2 * Real.sin ((6 / 100 : ℝ) * t)] := by
  rfl

/-- Pointwise evaluation of `ex2Ref`. -/
@[simp, grind =]
theorem ex2Ref_apply (t : ℕ) :
    ex2Ref t = ![Real.sin ((6 / 100 : ℝ) * t), 2 * Real.sin ((6 / 100 : ℝ) * t)] := by rfl

/-- Column-selection matrix `Z = I_N ⊗ [1, 0]ᵀ ∈ ℝ^{(N * 2) × N}`. -/
def ex2Z (N : ℕ) : Matrix (Fin (N * 2)) (Fin N) ℝ :=
  Matrix.of fun row j ↦
    if (finProdFinEquiv.symm row).1 = j ∧ (finProdFinEquiv.symm row).2 = 0 then 1 else 0

/-- Column-space basis matrix `H₁ = G * Z ∈ ℝ^{(N * 2) × N}` for `liftedToeplitz ex2Sys 1 N`. -/
def ex2H₁ (N : ℕ) : Matrix (Fin (N * 2)) (Fin N) ℝ :=
  liftedToeplitz ex2Sys 1 N * ex2Z N

/-- Complementary basis matrix `H₂ = I_N ⊗ [0, 1]ᵀ ∈ ℝ^{(N * 2) × (N * 2 - N)}`. -/
def ex2H₂ (N : ℕ) : Matrix (Fin (N * 2)) (Fin (N * 2 - N)) ℝ :=
  Matrix.of fun row j ↦
    if (finProdFinEquiv.symm row).1.1 = j.1 ∧ (finProdFinEquiv.symm row).2 = 1 then 1 else 0

/-- Left-inverse upper transpose block `F₁ ∈ ℝ^{(N * 2) × N}` representing `F₁ᵀ = L⁻¹ ⊗ [1, 0]`. -/
def ex2F₁ (N : ℕ) : Matrix (Fin (N * 2)) (Fin N) ℝ :=
  Matrix.of fun row t ↦
    let s := (finProdFinEquiv.symm row).1
    let b := (finProdFinEquiv.symm row).2
    if b = 0 then
      if t.1 = s.1 then 1 else if s.1 + 1 = t.1 then -1 else 0
    else 0

/-- Left-inverse lower transpose block `F₂ ∈ ℝ^{(N * 2) × (N * 2 - N)}` representing
`F₂ᵀ = I_N ⊗ [-2, 1]`. -/
def ex2F₂ (N : ℕ) : Matrix (Fin (N * 2)) (Fin (N * 2 - N)) ℝ :=
  Matrix.of fun row j ↦
    let s := (finProdFinEquiv.symm row).1
    let b := (finProdFinEquiv.symm row).2
    if s.1 = j.1 then (if b = 0 then -2 else 1) else 0

private def ex2W (N : ℕ) : Matrix (Fin N) (Fin (N * 2)) ℝ :=
  Matrix.of fun s col ↦
    if s = (finProdFinEquiv.symm col).1 then
      if (finProdFinEquiv.symm col).2 = 0 then 1 else -1
    else 0

private lemma ex2Z_entry (N : ℕ) (s j : Fin N) (b : Fin 2) :
    ex2Z N (finProdFinEquiv (s, b)) j = if s = j ∧ b = 0 then 1 else 0 := by
  simp only [ex2Z, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma ex2H₂_entry (N : ℕ) (s : Fin N) (b : Fin 2) (j : Fin (N * 2 - N)) :
    ex2H₂ N (finProdFinEquiv (s, b)) j = if s.1 = j.1 ∧ b = 1 then 1 else 0 := by
  simp only [ex2H₂, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma ex2F₁_entry (N : ℕ) (s t : Fin N) (b : Fin 2) :
    ex2F₁ N (finProdFinEquiv (s, b)) t =
      if b = 0 then
        if t.1 = s.1 then 1 else if s.1 + 1 = t.1 then -1 else 0
      else 0 := by
  simp only [ex2F₁, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma ex2F₂_entry (N : ℕ) (s : Fin N) (b : Fin 2) (j : Fin (N * 2 - N)) :
    ex2F₂ N (finProdFinEquiv (s, b)) j =
      if s.1 = j.1 then (if b = 0 then -2 else 1) else 0 := by
  simp only [ex2F₂, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma ex2W_entry (N : ℕ) (s u : Fin N) (b : Fin 2) :
    ex2W N s (finProdFinEquiv (u, b)) =
      if s = u then (if b = 0 then 1 else -1) else 0 := by
  simp only [ex2W, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma ex2G₀_entry (a b : Fin 2) :
    Matrix.of ![![(1 : ℝ), -1], ![2, -2]] a b =
      (if a = 0 then 1 else 2) * (if b = 0 then 1 else -1) := by
  fin_cases a <;> fin_cases b <;> norm_num

private lemma ex2H₁_entry (N : ℕ) (t j : Fin N) (a : Fin 2) :
    ex2H₁ N (finProdFinEquiv (t, a)) j =
      if j.1 ≤ t.1 then (if a = 0 then 1 else 2) else 0 := by
  rw [ex2H₁, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [liftedToeplitz_apply, Equiv.symm_apply_apply, ex2Z_entry, ex2Sys_markovParam_eq]
  rw [Finset.sum_eq_single j]
  · rw [Fin.sum_univ_two, ex2G₀_entry a 0, ex2G₀_entry a 1]
    fin_cases a <;> simp
  · intro s _ hsj
    rw [Fin.sum_univ_two]
    simp [hsj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma ex2_liftedToeplitz_eq_H₁_mul_W (N : ℕ) :
    liftedToeplitz ex2Sys 1 N = ex2H₁ N * ex2W N := by
  ext row col
  obtain ⟨⟨t, a⟩, rfl⟩ := finProdFinEquiv.surjective row
  obtain ⟨⟨u, b⟩, rfl⟩ := finProdFinEquiv.surjective col
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · simp only [ex2H₁_entry, ex2W_entry, ↓reduceIte, liftedToeplitz_apply, Equiv.symm_apply_apply,
      ex2Sys_markovParam_eq]
    rw [ex2G₀_entry a b]
    split_ifs <;> ring
  · intro s _ hsu
    rw [ex2W_entry, ite_eq_right_iff.mpr fun h ↦ absurd h hsu, mul_zero]
  · intro hu
    exact absurd (Finset.mem_univ u) hu

private lemma ex2F₁_transpose_mul_H₁ (N : ℕ) : (ex2F₁ N)ᵀ * ex2H₁ N = 1 := by
  ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.one_apply]
  have hsum : (∑ s : Fin N, ∑ b : Fin 2,
      (ex2F₁ N)ᵀ i (finProdFinEquiv (s, b)) * ex2H₁ N (finProdFinEquiv (s, b)) j) =
      ∑ s : Fin N,
        (if i.1 = s.1 then (1 : ℝ) else if s.1 + 1 = i.1 then -1 else 0) *
          (if j.1 ≤ s.1 then 1 else 0) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, ex2F₁_entry, ex2H₁_entry]
    norm_num
  rw [hsum]
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [Finset.sum_eq_single i]
    · simp only [Fin.ext_iff, hi0, ↓reduceIte, one_mul]
      by_cases hj0 : j.1 = 0
      · have heq : (0 : ℕ) = j.1 := hj0.symm
        simp [heq]
      · have hnle : ¬ j.1 ≤ 0 := by omega
        have hne : (0 : ℕ) ≠ j.1 := Ne.symm hj0
        simp [hnle, hne]
    · intro s _ hsi
      have hne : i.1 ≠ s.1 := fun h ↦ hsi (Fin.ext h.symm)
      have hne2 : s.1 + 1 ≠ i.1 := by omega
      simp [hne, hne2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · let iPrev : Fin N := ⟨i.1 - 1, by omega⟩
    have hne_prev : i ≠ iPrev := fun h ↦ by
      have := congrArg Fin.val h; dsimp [iPrev] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_prev.symm, Finset.mem_univ iPrev⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase iPrev,
        (if i.1 = x.1 then (1 : ℝ) else if x.1 + 1 = i.1 then -1 else 0) *
          (if j.1 ≤ x.1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ iPrev := (Finset.mem_erase.mp hx).1
      have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have h1 : i.1 ≠ x.1 := fun h ↦ hx2 (Fin.ext h.symm)
      have h2 : x.1 + 1 ≠ i.1 := fun h ↦ hx1 (Fin.ext (by dsimp [iPrev]; omega))
      simp [h1, h2]
    rw [hrest, add_zero]
    have hiPrev1 : i.1 ≠ iPrev.1 := by dsimp [iPrev]; omega
    have hiPrev2 : iPrev.1 + 1 = i.1 := by dsimp [iPrev]; omega
    simp only [↓reduceIte, one_mul, hiPrev1, hiPrev2, neg_one_mul, Fin.ext_iff]
    by_cases hij : i.1 = j.1
    · have h2 : ¬ j.1 ≤ iPrev.1 := by dsimp [iPrev]; omega
      simp [hij, h2]
    · by_cases hle : j.1 ≤ i.1
      · have h2 : j.1 ≤ iPrev.1 := by dsimp [iPrev]; omega
        simp [hij, hle, h2]
      · have h2 : ¬ j.1 ≤ iPrev.1 := by dsimp [iPrev]; omega
        simp [hij, hle, h2]

private lemma ex2F₁_transpose_mul_H₂ (N : ℕ) : (ex2F₁ N)ᵀ * ex2H₂ N = 0 := by
  ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, ex2F₁_entry, ex2H₂_entry]
  norm_num

private lemma ex2F₂_transpose_mul_H₁ (N : ℕ) : (ex2F₂ N)ᵀ * ex2H₁ N = 0 := by
  ext j k
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, ex2F₂_entry, ex2H₁_entry]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10]
  split_ifs <;> ring

private lemma ex2F₂_transpose_mul_H₂ (N : ℕ) : (ex2F₂ N)ᵀ * ex2H₂ N = 1 := by
  ext i j
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.one_apply]
  let s_i : Fin N := ⟨i.1, by omega⟩
  rw [Finset.sum_eq_single s_i]
  · rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Matrix.transpose_apply, ex2F₂_entry, ex2H₂_entry, s_i, h01, h10, and_false,
      and_true, ↓reduceIte, mul_zero, zero_add, one_mul, Fin.ext_iff]
  · intro s _ hs
    have hne : s.1 ≠ i.1 := fun h ↦ hs (Fin.ext h)
    rw [Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, ex2F₂_entry, ex2H₂_entry, hne, ↓reduceIte, zero_mul,
      add_zero]
  · intro hs; exact absurd (Finset.mem_univ s_i) hs

private lemma ex2_H₁_F₁_add_H₂_F₂ (N : ℕ) :
    ex2H₁ N * (ex2F₁ N)ᵀ + ex2H₂ N * (ex2F₂ N)ᵀ = 1 := by
  let e : Fin N ⊕ Fin (N * 2 - N) ≃ Fin (N * 2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let H : Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ :=
    Matrix.of fun r c ↦ match e.symm c with
      | Sum.inl j => ex2H₁ N r j
      | Sum.inr j => ex2H₂ N r j
  let FT : Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ :=
    Matrix.of fun r c ↦ match e.symm r with
      | Sum.inl i => (ex2F₁ N)ᵀ i c
      | Sum.inr i => (ex2F₂ N)ᵀ i c
  have hleft : FT * H = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨r', rfl⟩ := e.surjective r
    obtain ⟨c', rfl⟩ := e.surjective c
    simp only [FT, H, Matrix.of_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
    cases r' with
    | inl i =>
      cases c' with
      | inl j =>
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congr_fun (congr_fun (ex2F₁_transpose_mul_H₁ N) i) j
      | inr j =>
        simpa [Matrix.mul_apply] using
          congr_fun (congr_fun (ex2F₁_transpose_mul_H₂ N) i) j
    | inr i =>
      cases c' with
      | inl j =>
        simpa [Matrix.mul_apply] using
          congr_fun (congr_fun (ex2F₂_transpose_mul_H₁ N) i) j
      | inr j =>
        simpa [Matrix.mul_apply, Matrix.one_apply] using
          congr_fun (congr_fun (ex2F₂_transpose_mul_H₂ N) i) j
  have hright : H * FT = 1 := mul_eq_one_comm.mp hleft
  have hsum : H * FT = ex2H₁ N * (ex2F₁ N)ᵀ + ex2H₂ N * (ex2F₂ N)ᵀ := by
    ext r c
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    simp only [H, FT, Matrix.of_apply, Equiv.symm_apply_apply]
  exact hsum.symm.trans hright

private lemma ex2_range_H₁ (N : ℕ) :
    LinearMap.range (ex2H₁ N).mulVecLin =
      LinearMap.range (liftedToeplitz ex2Sys 1 N).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨ex2Z N *ᵥ w, by simp [ex2H₁, mulVec_mulVec]⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨ex2W N *ᵥ u, ?_⟩
    simpa only [mulVecLin_apply, mulVec_mulVec] using
      (congrArg (fun M ↦ M *ᵥ u) (ex2_liftedToeplitz_eq_H₁_mul_W N)).symm

private lemma ex2_rank_liftedToeplitz (N : ℕ) : (liftedToeplitz ex2Sys 1 N).rank = N := by
  have hinj : Function.Injective (ex2H₁ N).mulVec := by
    intro x y hxy
    have h1 : ((ex2F₁ N)ᵀ * ex2H₁ N) *ᵥ x = ((ex2F₁ N)ᵀ * ex2H₁ N) *ᵥ y := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
    simpa [ex2F₁_transpose_mul_H₁] using h1
  have hrankH₁ : (ex2H₁ N).rank = N := by
    simpa using (rank_eq_card_iff_mulVec_injective (ex2H₁ N)).mpr hinj
  rw [Matrix.rank, ← ex2_range_H₁, ← Matrix.rank, hrankH₁]

/-- Explicit `ColumnSpaceDecomp` for `liftedToeplitz ex2Sys 1 N` of rank `N` using `H₁ = G * Z`
and `H₂ = I_N ⊗ [0, 1]ᵀ`. -/
def ex2ColumnSpaceDecomp (N : ℕ) : ColumnSpaceDecomp (liftedToeplitz ex2Sys 1 N) N where
  rank_eq := ex2_rank_liftedToeplitz N
  H₁ := ex2H₁ N
  H₂ := ex2H₂ N
  F₁ := ex2F₁ N
  F₂ := ex2F₂ N
  range_H₁ := ex2_range_H₁ N
  F₁_transpose_mul_H₁ := ex2F₁_transpose_mul_H₁ N
  F₁_transpose_mul_H₂ := ex2F₁_transpose_mul_H₂ N
  F₂_transpose_mul_H₁ := ex2F₂_transpose_mul_H₁ N
  F₂_transpose_mul_H₂ := ex2F₂_transpose_mul_H₂ N
  H₁_F₁_add_H₂_F₂ := ex2_H₁_F₁_add_H₂_F₂ N

/-- The sinusoidal desired reference `ex2Ref` is 2-D trackable over every horizon `N : ℕ`. -/
theorem ex2Ref_isTrackable2D (N : ℕ) : IsTrackable2D ex2Sys 1 N ex2Ref := by
  rw [isTrackable2D_iff_mem_trackabilitySubspace ex2Sys_hasUniformRelativeDegree,
    mem_trackabilitySubspace_iff, isTrackable_iff_F₂_transpose_mulVec (ex2ColumnSpaceDecomp N)]
  ext j
  rw [mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [ex2ColumnSpaceDecomp, Matrix.transpose_apply, ex2F₂_entry, h10, ↓reduceIte,
    liftOutputRef_def, liftVec_apply, Equiv.symm_apply_apply, ex2Ref_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> ring

/-- Specialization of `ex2Ref_isTrackable2D` to the horizon `N = 100`. -/
theorem ex2Ref_isTrackable2D_100 : IsTrackable2D ex2Sys 1 100 ex2Ref :=
  ex2Ref_isTrackable2D 100

/-- Diagonal `2 × 2` single-step gain block `K₀ = diag(3/2, 73/100)`. -/
noncomputable def ex2K₀ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![3 / 2, 73 / 100]

/-- Block-diagonal 2-D gain `K = I_N ⊗ K₀` on horizon `N`. -/
noncomputable def ex2Kblk (N : ℕ) : Fin N → Fin N → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t i ↦ if t = i then ex2K₀ else 0

/-- Definitional unfolding of `ex2Kblk`. -/
theorem ex2Kblk_def (N : ℕ) :
    ex2Kblk N = fun t i ↦ if t = i then ex2K₀ else 0 := by rfl

/-- Evaluation of `ex2Kblk`. -/
@[simp, grind =]
theorem ex2Kblk_apply (N : ℕ) (t i : Fin N) :
    ex2Kblk N t i = if t = i then ex2K₀ else 0 := by rfl

/-- Reduced closed-loop matrix `I - F₁ᵀ * G * K * H₁` on `ℝ^{N × N}` for `ex2Sys` under
`ex2Kblk N`. -/
noncomputable def ex2ClosedLoop (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (ex2ColumnSpaceDecomp N).F₁ᵀ * liftedToeplitz ex2Sys 1 N *
    assembleBlockGain (ex2Kblk N) * (ex2ColumnSpaceDecomp N).H₁

private lemma ex2_F₁_transpose_mul_G (N : ℕ) :
    (ex2ColumnSpaceDecomp N).F₁ᵀ * liftedToeplitz ex2Sys 1 N = ex2W N := by
  calc (ex2ColumnSpaceDecomp N).F₁ᵀ * liftedToeplitz ex2Sys 1 N
      = (ex2F₁ N)ᵀ * (ex2H₁ N * ex2W N) := by
        rw [← ex2_liftedToeplitz_eq_H₁_mul_W]; rfl
    _ = ((ex2F₁ N)ᵀ * ex2H₁ N) * ex2W N := (Matrix.mul_assoc _ _ _).symm
    _ = ex2W N := by rw [ex2F₁_transpose_mul_H₁, Matrix.one_mul]

/-- Exact symbolic entrywise formula for `ex2ClosedLoop N`: lower triangular with diagonal entries
`96 / 100` (`0.96`) and subdiagonal entries `-4 / 100` (`-0.04`). -/
theorem ex2ClosedLoop_apply (N : ℕ) (t s : Fin N) :
    ex2ClosedLoop N t s =
      if t = s then 96 / 100 else if s < t then -4 / 100 else 0 := by
  have hWK : (ex2W N * assembleBlockGain (ex2Kblk N) * ex2H₁ N) t s =
      if s.1 ≤ t.1 then (4 / 100 : ℝ) else 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · rw [Fin.sum_univ_two]
      have hK0 : ∀ b : Fin 2,
          (assembleBlockGain (ex2Kblk N) * ex2H₁ N) (finProdFinEquiv (t, b)) s =
            if s.1 ≤ t.1 then (if b = 0 then (3 / 2 : ℝ) else 73 / 100 * 2) else 0 := by
        intro b
        rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single t]
        · rw [Fin.sum_univ_two]
          simp only [assembleBlockGain_apply, Equiv.symm_apply_apply, ex2Kblk_apply, ↓reduceIte,
            ex2H₁_entry]
          fin_cases b <;> simp [ex2K₀]
        · intro i _ hit
          have hti : t ≠ i := hit.symm
          rw [Fin.sum_univ_two]
          simp only [assembleBlockGain_apply, Equiv.symm_apply_apply, ex2Kblk_apply, hti,
            ↓reduceIte, Matrix.zero_apply, zero_mul, add_zero]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [ex2W_entry, ↓reduceIte, h10, hK0]
      split_ifs <;> norm_num
    · intro u _ hut
      have htu : t ≠ u := hut.symm
      rw [Fin.sum_univ_two]
      simp only [ex2W_entry, htu, ↓reduceIte, zero_mul, add_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have heq : ex2ClosedLoop N = 1 - ex2W N * assembleBlockGain (ex2Kblk N) * ex2H₁ N := by
    change 1 - (ex2ColumnSpaceDecomp N).F₁ᵀ * liftedToeplitz ex2Sys 1 N *
        assembleBlockGain (ex2Kblk N) * (ex2ColumnSpaceDecomp N).H₁ = _
    rw [ex2_F₁_transpose_mul_G]
    rfl
  rw [heq, Matrix.sub_apply, Matrix.one_apply, hWK]
  by_cases hts : t = s
  · subst hts; simp; norm_num
  · by_cases hlt : s < t
    · have hle : s.1 ≤ t.1 := hlt.le
      simp only [hts, hlt, hle, ↓reduceIte]
      norm_num
    · have hnle : ¬ s.1 ≤ t.1 := fun h ↦ hlt (lt_of_le_of_ne h (Ne.symm hts))
      simp [hts, hlt, hnle]

/-- `ex2ClosedLoop N` is lower triangular for every horizon `N`. -/
theorem ex2ClosedLoop_isLowerTriangular (N : ℕ) : (ex2ClosedLoop N).IsLowerTriangular := by
  intro t s hlt
  have hts : t < s := hlt
  have hne : t ≠ s := ne_of_lt hts
  have hnotlt : ¬ s < t := not_lt_of_gt hts
  rw [ex2ClosedLoop_apply]
  simp [hne, hnotlt]

/-- Characteristic determinant identity `det(μ I - ex2ClosedLoop N) = (μ - 96/100)^N`. -/
theorem det_sub_ex2ClosedLoop (N : ℕ) (μ : ℂ) :
    (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ -
        (ex2ClosedLoop N).map Complex.ofRealHom).det =
      (μ - (96 / 100 : ℂ)) ^ N := by
  set M := algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - (ex2ClosedLoop N).map Complex.ofRealHom
  have hlow : M.IsLowerTriangular := by
    intro t s hlt
    have hts : t < s := hlt
    have h0 : ex2ClosedLoop N t s = 0 := ex2ClosedLoop_isLowerTriangular N hlt
    have hne : t ≠ s := ne_of_lt hts
    simp [M, Algebra.algebraMap_eq_smul_one, hne, h0]
  rw [Matrix.det_of_isLowerTriangular M hlow]
  have hdiag : ∀ i : Fin N, M i i = μ - (96 / 100 : ℂ) := fun i ↦ by
    simp [M, Algebra.algebraMap_eq_smul_one, ex2ClosedLoop_apply]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma spectrum_ex2ClosedLoop {N : ℕ} (hN : 0 < N) :
    spectrum ℂ ((ex2ClosedLoop N).map Complex.ofRealHom) = {(96 / 100 : ℂ)} := by
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    det_sub_ex2ClosedLoop, pow_eq_zero_iff hN.ne', sub_eq_zero, Set.mem_singleton_iff]

/-- For every positive horizon `0 < N`, the spectral radius of `ex2ClosedLoop N` is `96 / 100`
(`0.96`). -/
theorem ex2ClosedLoop_spectralRadius {N : ℕ} (hN : 0 < N) :
    spectralRadius ℂ ((ex2ClosedLoop N).map Complex.ofRealHom) = ENNReal.ofReal (96 / 100) := by
  rw [spectralRadius_eq_of_unital, spectrum_ex2ClosedLoop hN, iSup_singleton]
  have hnorm : ‖(96 / 100 : ℂ)‖ = (96 / 100 : ℝ) := by norm_num
  rw [ENNReal.ofReal, ← hnorm]
  congr 1
  ext
  simp
  norm_num

/-- At `N = 100`, the reduced closed-loop spectral radius equals `0.96`. -/
theorem ex2ClosedLoop_spectralRadius_100 :
    spectralRadius ℂ ((ex2ClosedLoop 100).map Complex.ofRealHom) =
      ENNReal.ofReal (96 / 100) :=
  ex2ClosedLoop_spectralRadius (by decide)

/-- The diagonal block gain `ex2Kblk N` satisfies `HasReducedGainCondition` for every horizon
`N : ℕ`. -/
theorem ex2Kblk_hasReducedGainCondition (N : ℕ) :
    HasReducedGainCondition (ex2ColumnSpaceDecomp N) (assembleBlockGain (ex2Kblk N)) := by
  rw [hasReducedGainCondition_iff]
  change spectralRadius ℂ ((ex2ClosedLoop N).map Complex.ofRealHom) < 1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : (ex2ClosedLoop 0).map Complex.ofRealHom = 0 := Subsingleton.elim _ _
    rw [hzero, spectrum.spectralRadius_zero]
    exact zero_lt_one
  · rw [ex2ClosedLoop_spectralRadius hN, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)

/-- Under the diagonal block gain `ex2Kblk N`, the 2-D ILC updating law achieves exact asymptotic
horizon tracking of `ex2Ref` from every initial input `u₀`. -/
theorem ex2_tracksOverHorizon (N : ℕ) (u₀ : ℕ → Fin 2 → ℝ) :
    TracksOverHorizon ex2Sys 1 N (twoDimILCInput ex2Sys 1 N (ex2Kblk N) ex2Ref u₀) ex2Ref :=
  tracksOverHorizon_twoDimILCInput_of_hasReducedGainCondition
    ex2Sys_hasUniformRelativeDegree (ex2Ref_isTrackable2D N)
    (ex2Kblk_hasReducedGainCondition N) u₀

/-- Specialization of `ex2_tracksOverHorizon` to the benchmark horizon `N = 100` from every
initial input `u₀` (including `u₀ = 0`). -/
theorem ex2_tracksOverHorizon_100 (u₀ : ℕ → Fin 2 → ℝ) :
    TracksOverHorizon ex2Sys 1 100 (twoDimILCInput ex2Sys 1 100 (ex2Kblk 100) ex2Ref u₀)
      ex2Ref :=
  ex2_tracksOverHorizon 100 u₀

end Example2

end Papers.arxiv_2101_04345
