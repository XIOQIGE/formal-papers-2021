module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Chen, Ya Wang, and Yu-Xia Liang, "On
   quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball",
   arXiv:2102.03576, https://arxiv.org/abs/2102.03576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03576.Decomposition
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-Sided Quasi-Invertible Intertwiner `X_j` and Unboundedness of `Y_j`

This module formalizes all mathematically sound components of the proof of Theorem 1 in
Chen–Wang–Liang (`arXiv:2102.03576`, `similarity.tex:141-248`):

1. The explicit diagonal weights `c_{kj}` (`intertwinerCoeff`) and their uniform upper bound.
2. The bounded, quasi-invertible one-sided intertwining operators `X_j : A_α^2(𝔹_N) →L[ℂ] 𝒜_j`
   satisfying `X_j M_z = M_j X_j` (`intertwinerOp_comp_mulZOp`, `quasiInvertible_intertwinerOp`).
3. The assembled global bounded quasi-invertible operator
   `Y : ⨁_1^{∏ n_i} A_α^2(𝔹_N) →L[ℂ] A_α^2(𝔹_N)` satisfying
   `M_{z^n} Y = Y (⨁_1^{∏ n_i} M_z)` (`mulMonomialOp_comp_globalIntertwinerOp`,
   `quasiInvertible_globalIntertwinerOp`).
4. The asymptotic vanishing `liminf_{|k| → ∞} c_{kj} = 0` along a sequence with `|k(t)| → ∞`,
   implying that `X_j` is not invertible (`not_exists_leftInverse_intertwinerOp`) and that the
   formal inverse `Y_j e_{nk+j} = c_{kj}⁻¹ e_k` proposed at `similarity.tex:246` does not define a
   bounded operator on `𝒜_j` (`not_exists_bounded_reverseIntertwiner`).

## Main declarations

- `Papers.arxiv_2102_03576.intertwinerCoeff`, `intertwinerCoeff_pos`, `intertwinerCoeff_le`:
  diagonal weights `c_{kj}` and uniform upper bound.
- `Papers.arxiv_2102_03576.intertwinerOp`, `intertwinerOp_monomialBasisVec`,
  `intertwinerOp_comp_mulZOp`, `quasiInvertible_intertwinerOp`:
  bounded quasi-invertible intertwiner `X_j : A_α^2(𝔹_N) →L[ℂ] 𝒜_j`.
- `Papers.arxiv_2102_03576.globalIntertwinerOp`,
  `mulMonomialOp_comp_globalIntertwinerOp`, `quasiInvertible_globalIntertwinerOp`:
  global one-sided bounded quasi-invertible intertwiner `M_{z^n} Y = Y (⨁ M_z)`.
- `Papers.arxiv_2102_03576.exists_seq_tendsto_intertwinerCoeff_zero`,
  `not_exists_leftInverse_intertwinerOp`, `not_exists_bounded_reverseIntertwiner`:
  vanishing of `c_{kj}`, non-invertibility of `X_j`, and unboundedness of `Y_j`.

## Source correspondence

- `similarity.tex:141-154` (`arXiv:2102.03576`): definition of `X_j`, `c_{kj}`, and
  `X_j M_z = M_j X_j`.
- `similarity.tex:155-244` (`arXiv:2102.03576`): proof that `liminf_{|k| → ∞} c_{kj} = 0` and
  `X_j` is not invertible.
- `similarity.tex:246-248` (`arXiv:2102.03576`): quasi-invertibility of `X_j` and unboundedness of
  the formal inverse `Y_j`.

## Formalization Notes

At `similarity.tex:246-248`, the paper observes `limsup_{|k| → ∞} b_{kj} = ∞` (where
`b_{kj} = c_{kj}⁻¹`) yet treats `Y_j` as a bounded quasi-invertible operator in
`ℒ(𝒜_j, A_α^2(𝔹_N))`. `not_exists_bounded_reverseIntertwiner` proves that no such bounded operator
`Y_j` exists; `Disproof.lean` shows further that Theorem 1 itself is false.
-/

public section

namespace Papers.arxiv_2102_03576

open Complex Filter
open PaperLib
open scoped BigOperators InnerProductSpace Topology

/-! ### Diagonal Weights `c_{kj}` and Elementary Monotonicity Bounds -/

section IntertwinerCoeff

/-- The diagonal intertwining weight `c_{kj}` from `similarity.tex:143`. -/
noncomputable def intertwinerCoeff {N : ℕ} (α : ℝ) (n j k : Fin N → ℕ) : ℝ :=
  Real.sqrt
    (((multiFact (multiAddMul n k j) : ℝ) *
      Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) *
      Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1)) /
     ((multiFact k : ℝ) * (multiFact j : ℝ) *
      Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1) *
      Real.Gamma ((N : ℝ) + α + 1)))

/-- Definitional unfolding of `intertwinerCoeff`. -/
theorem intertwinerCoeff_def {N : ℕ} (α : ℝ) (n j k : Fin N → ℕ) :
    intertwinerCoeff α n j k =
      Real.sqrt
        (((multiFact (multiAddMul n k j) : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) *
          Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1)) /
         ((multiFact k : ℝ) * (multiFact j : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1) *
          Real.Gamma ((N : ℝ) + α + 1))) := by
  rw [intertwinerCoeff]

/-- Every diagonal weight `c_{kj}` is strictly positive when `α > -1`. -/
theorem intertwinerCoeff_pos {N : ℕ} {α : ℝ} (hα : -1 < α) (n j k : Fin N → ℕ) :
    0 < intertwinerCoeff α n j k := by
  rw [intertwinerCoeff_def]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ ((multiAbs k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ ((multiAbs j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnkj0 : (0 : ℝ) ≤ ((multiAbs (multiAddMul n k j) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf1 : (0 : ℝ) < (multiFact (multiAddMul n k j) : ℝ) :=
    Nat.cast_pos.mpr (multiFact_pos _)
  have hf2 : (0 : ℝ) < (multiFact k : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
  have hf3 : (0 : ℝ) < (multiFact j : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
  have hG1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG4 : 0 < Real.Gamma ((N : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

/-- Factorization of `c_{kj}^2` into the base factor, `I_1`, and `I_2`
(`similarity.tex:157-160`). -/
theorem intertwinerCoeff_sq_factor {N : ℕ} {α : ℝ} (hα : -1 < α) (n j k : Fin N → ℕ) :
    intertwinerCoeff α n j k ^ 2 =
      (Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
        ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1))) *
      ((((multiAbs (multiAddMul n k j)).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1)) /
        (((multiAbs k).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1))) *
      (((multiFact (multiAddMul n k j) : ℝ) * ((multiAbs k).factorial : ℝ)) /
        (((multiAbs (multiAddMul n k j)).factorial : ℝ) * (multiFact k : ℝ))) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ ((multiAbs k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ ((multiAbs j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnkj0 : (0 : ℝ) ≤ ((multiAbs (multiAddMul n k j) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf1 : (0 : ℝ) < (multiFact (multiAddMul n k j) : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
  have hf2 : (0 : ℝ) < (multiFact k : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
  have hf3 : (0 : ℝ) < (multiFact j : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
  have hG1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hG4 : 0 < Real.Gamma ((N : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have ha1 : ((multiAbs k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha2 : ((multiAbs (multiAddMul n k j)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [intertwinerCoeff_def, Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
  field_simp [hf2.ne', hf3.ne', hG3.ne', hG4.ne', ha1, ha2]

private lemma factorial_gamma_ratio_le_one {a b : ℕ} (hab : a ≤ b) {c : ℝ} (hc : 0 ≤ c) :
    ((b.factorial : ℝ) * Real.Gamma ((a : ℝ) + c + 1)) /
      ((a.factorial : ℝ) * Real.Gamma ((b : ℝ) + c + 1)) ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    have hf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hG : Real.Gamma ((a : ℝ) + c + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [div_self (mul_ne_zero hf hG)]
  | succ d ih =>
    have hstep : (((a + d + 1).factorial : ℝ) * Real.Gamma ((a : ℝ) + c + 1)) /
        ((a.factorial : ℝ) * Real.Gamma (((a + d + 1 : ℕ) : ℝ) + c + 1)) =
        (((a + d + 1 : ℕ) : ℝ) / (((a + d : ℕ) : ℝ) + c + 1)) *
        ((((a + d).factorial : ℝ) * Real.Gamma ((a : ℝ) + c + 1)) /
          ((a.factorial : ℝ) * Real.Gamma (((a + d : ℕ) : ℝ) + c + 1))) := by
      have hpos : (0 : ℝ) < ((a + d : ℕ) : ℝ) + c + 1 := by
        have h0 : (0 : ℝ) ≤ ((a + d : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hGstep : Real.Gamma (((a + d + 1 : ℕ) : ℝ) + c + 1) =
          (((a + d : ℕ) : ℝ) + c + 1) * Real.Gamma (((a + d : ℕ) : ℝ) + c + 1) := by
        have harg : (((a + d + 1 : ℕ) : ℝ) + c + 1) = (((a + d : ℕ) : ℝ) + c + 1) + 1 := by
          push_cast; ring
        rw [harg, Real.Gamma_add_one hpos.ne']
      rw [Nat.factorial_succ, Nat.cast_mul, hGstep]
      have hf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hG : Real.Gamma (((a + d : ℕ) : ℝ) + c + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
      field_simp [hf, hG, hpos.ne']
    rw [show a + (d + 1) = a + d + 1 by omega, hstep]
    have hpos : (0 : ℝ) < ((a + d : ℕ) : ℝ) + c + 1 := by
      have h0 : (0 : ℝ) ≤ ((a + d : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hfrac_le : (((a + d + 1 : ℕ) : ℝ) / (((a + d : ℕ) : ℝ) + c + 1)) ≤ 1 := by
      rw [div_le_one hpos]
      push_cast
      linarith
    have hprev_nonneg : 0 ≤ (((a + d).factorial : ℝ) * Real.Gamma ((a : ℝ) + c + 1)) /
        ((a.factorial : ℝ) * Real.Gamma (((a + d : ℕ) : ℝ) + c + 1)) := by
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have hG1 : 0 < Real.Gamma ((a : ℝ) + c + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma (((a + d : ℕ) : ℝ) + c + 1) := Real.Gamma_pos_of_pos hpos
      positivity
    calc
      (((a + d + 1 : ℕ) : ℝ) / (((a + d : ℕ) : ℝ) + c + 1)) *
          ((((a + d).factorial : ℝ) * Real.Gamma ((a : ℝ) + c + 1)) /
            ((a.factorial : ℝ) * Real.Gamma (((a + d : ℕ) : ℝ) + c + 1)))
        ≤ 1 * 1 := mul_le_mul hfrac_le (ih (Nat.le_add_right a d)) hprev_nonneg zero_le_one
      _ = 1 := one_mul 1

private lemma multinomial_inv_antitone {N : ℕ} {a b : Fin N → ℕ} (hab : ∀ i, a i ≤ b i) :
    (multiFact b : ℝ) / ((multiAbs b).factorial : ℝ) ≤
      (multiFact a : ℝ) / ((multiAbs a).factorial : ℝ) := by
  suffices ∀ d : ℕ, ∀ b : Fin N → ℕ, (∀ i, a i ≤ b i) → (∑ i : Fin N, (b i - a i)) = d →
      (multiFact b : ℝ) / ((multiAbs b).factorial : ℝ) ≤
        (multiFact a : ℝ) / ((multiAbs a).factorial : ℝ) from
    this (∑ i : Fin N, (b i - a i)) b hab rfl
  intro d
  induction d with
  | zero =>
    intro b hle hsum
    have hba : b = a := by
      funext i
      have hi : b i - a i = 0 := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have := hle i
      omega
    rw [hba]
  | succ d ih =>
    intro b hle hsum
    have hex : ∃ i₀ : Fin N, a i₀ < b i₀ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : Fin N, (b i - a i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hnone i)
      omega
    rcases hex with ⟨i₀, hi₀⟩
    let b' : Fin N → ℕ := Function.update b i₀ (b i₀ - 1)
    have hle' : ∀ i, a i ≤ b' i := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp only [b', Function.update_self]; omega
      · simp only [b', Function.update_of_ne hi]; exact hle i
    have hsum' : ∑ i : Fin N, (b' i - a i) = d := by
      have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ b' i - a i)
        (Finset.mem_univ i₀)).symm
      have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i ↦ b i - a i)
        (Finset.mem_univ i₀)).symm
      have herase : ∑ i ∈ Finset.univ.erase i₀, (b' i - a i) =
          ∑ i ∈ Finset.univ.erase i₀, (b i - a i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [b', hne]
      rw [hsplit1, herase]
      rw [hsplit2] at hsum
      simp only [b', Function.update_self]
      omega
    have habs : multiAbs b = multiAbs b' + 1 := by
      rw [multiAbs_def, multiAbs_def]
      rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ i₀)]
      have herase : ∑ i ∈ Finset.univ.erase i₀, b' i = ∑ i ∈ Finset.univ.erase i₀, b i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [b', (Finset.mem_erase.mp hi).1]
      rw [herase]
      simp only [b', Function.update_self]
      omega
    have hfact : multiFact b = b i₀ * multiFact b' := by
      rw [multiFact_def, multiFact_def]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (b i).factorial) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ (b' i).factorial) (Finset.mem_univ i₀)]
      have herase : ∏ i ∈ Finset.univ.erase i₀, (b' i).factorial =
          ∏ i ∈ Finset.univ.erase i₀, (b i).factorial := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [b', (Finset.mem_erase.mp hi).1]
      rw [herase]
      simp only [b', Function.update_self]
      have hbi : (b i₀).factorial = b i₀ * (b i₀ - 1).factorial := by
        cases h : b i₀ with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      rw [hbi, mul_assoc]
    have hstep_le : (multiFact b : ℝ) / ((multiAbs b).factorial : ℝ) ≤
        (multiFact b' : ℝ) / ((multiAbs b').factorial : ℝ) := by
      rw [hfact, habs, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have hbi_le : b i₀ ≤ multiAbs b' + 1 := by
        rw [← habs, multiAbs_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hbi_le_r : (b i₀ : ℝ) ≤ ((multiAbs b' + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hbi_le
      have hden_pos : (0 : ℝ) < ((multiAbs b' + 1 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < ((multiAbs b').factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmul_eq : ((b i₀ : ℝ) * (multiFact b' : ℝ)) /
          (((multiAbs b' + 1 : ℕ) : ℝ) * ((multiAbs b').factorial : ℝ)) =
          ((b i₀ : ℝ) / ((multiAbs b' + 1 : ℕ) : ℝ)) *
          ((multiFact b' : ℝ) / ((multiAbs b').factorial : ℝ)) := by
        field_simp [hden_pos.ne', hfac_pos.ne']
      rw [hmul_eq]
      calc
        ((b i₀ : ℝ) / ((multiAbs b' + 1 : ℕ) : ℝ)) *
            ((multiFact b' : ℝ) / ((multiAbs b').factorial : ℝ))
          ≤ 1 * ((multiFact b' : ℝ) / ((multiAbs b').factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (div_le_one hden_pos).mpr hbi_le_r
        _ = (multiFact b' : ℝ) / ((multiAbs b').factorial : ℝ) := one_mul _
    exact hstep_le.trans (ih b' hle' hsum')

/-- Uniform upper bound on the diagonal weights `c_{kj}` for all `k ∈ ℕ^N` when `1 ≤ N` and
`1 ≤ n i` for all `i`. -/
theorem intertwinerCoeff_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j k : Fin N → ℕ) :
    intertwinerCoeff α n j k ≤
      Real.sqrt (Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
        ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1))) := by
  have hsq : intertwinerCoeff α n j k ^ 2 ≤
      Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
        ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1)) := by
    rw [intertwinerCoeff_sq_factor hα n j k]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hj0 : (0 : ℝ) ≤ ((multiAbs j : ℕ) : ℝ) := Nat.cast_nonneg _
    have hbase_nonneg : 0 ≤ Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
        ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1)) := by
      have hG1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) :=
        Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((N : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hf : (0 : ℝ) < (multiFact j : ℝ) := Nat.cast_pos.mpr (multiFact_pos j)
      positivity
    have hle_coord : ∀ i : Fin N, k i ≤ multiAddMul n k j i := fun i ↦ by
      rw [multiAddMul_apply]
      have hni := hn i
      have hmul : k i ≤ n i * k i := Nat.le_mul_of_pos_left (k i) hni
      omega
    have habs_le : multiAbs k ≤ multiAbs (multiAddMul n k j) := by
      rw [multiAbs_def, multiAbs_def]
      exact Finset.sum_le_sum fun i _ ↦ hle_coord i
    have hI1_le : (((multiAbs (multiAddMul n k j)).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1)) /
        (((multiAbs k).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1)) ≤ 1 := by
      have h1 := factorial_gamma_ratio_le_one habs_le (c := (N : ℝ) + α) (by linarith)
      have heq1 : ((multiAbs k : ℕ) : ℝ) + ((N : ℝ) + α) + 1 =
          (N : ℝ) + ((multiAbs k : ℕ) : ℝ) + α + 1 := by ring
      have heq2 : ((multiAbs (multiAddMul n k j) : ℕ) : ℝ) + ((N : ℝ) + α) + 1 =
          (N : ℝ) + ((multiAbs (multiAddMul n k j) : ℕ) : ℝ) + α + 1 := by ring
      simpa [heq1, heq2] using h1
    have hI1_nonneg : 0 ≤ (((multiAbs (multiAddMul n k j)).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1)) /
        (((multiAbs k).factorial : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1)) := by
      have hk0 : (0 : ℝ) ≤ ((multiAbs k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnkj0 : (0 : ℝ) ≤ ((multiAbs (multiAddMul n k j) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hG1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) :=
        Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1) :=
        Real.Gamma_pos_of_pos (by linarith)
      positivity
    have hI2_le : ((multiFact (multiAddMul n k j) : ℝ) * ((multiAbs k).factorial : ℝ)) /
        (((multiAbs (multiAddMul n k j)).factorial : ℝ) * (multiFact k : ℝ)) ≤ 1 := by
      have hanti := multinomial_inv_antitone hle_coord
      have hf : (0 : ℝ) < (multiFact k : ℝ) := Nat.cast_pos.mpr (multiFact_pos k)
      have ha : (0 : ℝ) < ((multiAbs k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have ha2 : (0 : ℝ) < ((multiAbs (multiAddMul n k j)).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_le_one (mul_pos ha2 hf)]
      have h1 := (div_le_div_iff₀ ha2 ha).mp hanti
      linarith
    have hI2_nonneg : 0 ≤ ((multiFact (multiAddMul n k j) : ℝ) * ((multiAbs k).factorial : ℝ)) /
        (((multiAbs (multiAddMul n k j)).factorial : ℝ) * (multiFact k : ℝ)) := by
      positivity
    calc
      (Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
          ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1))) *
        ((((multiAbs (multiAddMul n k j)).factorial : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1)) /
          (((multiAbs k).factorial : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j) : ℕ) + α + 1))) *
        (((multiFact (multiAddMul n k j) : ℝ) * ((multiAbs k).factorial : ℝ)) /
          (((multiAbs (multiAddMul n k j)).factorial : ℝ) * (multiFact k : ℝ)))
        ≤ (Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
            ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1))) * 1 * 1 := by
          refine mul_le_mul ?_ hI2_le hI2_nonneg (mul_nonneg hbase_nonneg zero_le_one)
          exact mul_le_mul_of_nonneg_left hI1_le hbase_nonneg
      _ = Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
            ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1)) := by ring
  exact Real.le_sqrt_of_sq_le hsq

end IntertwinerCoeff

/-! ### Bounded Diagonal Intertwiner `X_j` and Global One-Sided Intertwiner -/

section IntertwinerOperators

private noncomputable def diagLpOp {ι : Type*} (w : ι → ℂ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun i ↦ w i * x i, by
          change Memℓp (fun i ↦ w i * x i) 2
          have hx : Summable (fun i ↦ ‖x i‖ ^ (2 : ℝ)) := by
            have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
            simpa using (memℓp_gen_iff h2).mp (lp.memℓp x)
          refine memℓp_gen ?_
          have hsum : Summable (fun i ↦ ‖w i * x i‖ ^ (2 : ℝ)) := by
            refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (fun i ↦ ?_) (hx.mul_left (C ^ (2 : ℝ)))
            have hle : ‖w i * x i‖ ≤ C * ‖x i‖ := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
            calc
              ‖w i * x i‖ ^ (2 : ℝ) ≤ (C * ‖x i‖) ^ (2 : ℝ) :=
                Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
              _ = C ^ (2 : ℝ) * ‖x i‖ ^ (2 : ℝ) :=
                Real.mul_rpow hC0 (norm_nonneg _)
          simpa using hsum⟩
      map_add' := fun x y ↦ by
        ext i
        change w i * (x i + y i) = w i * x i + w i * y i
        ring
      map_smul' := fun c x ↦ by
        ext i
        change w i * (c * x i) = c * (w i * x i)
        ring }
    C
    (fun x ↦ by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have hx : Summable (fun i ↦ ‖x i‖ ^ (2 : ℝ)) := by
        simpa using (memℓp_gen_iff h2).mp (lp.memℓp x)
      have hwx : Summable (fun i ↦ ‖w i * x i‖ ^ (2 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (norm_nonneg _) _)
          (fun i ↦ ?_) (hx.mul_left (C ^ (2 : ℝ)))
        have hle : ‖w i * x i‖ ≤ C * ‖x i‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
        calc
          ‖w i * x i‖ ^ (2 : ℝ) ≤ (C * ‖x i‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
          _ = C ^ (2 : ℝ) * ‖x i‖ ^ (2 : ℝ) := Real.mul_rpow hC0 (norm_nonneg _)
      let y : lp (fun _ : ι ↦ ℂ) 2 := ⟨fun i ↦ w i * x i, by
        change Memℓp (fun i ↦ w i * x i) 2
        exact memℓp_gen (by simpa using hwx)⟩
      have hsq : ‖y‖ ^ (2 : ℝ) ≤ (C * ‖x‖) ^ (2 : ℝ) := by
        have hy_eq : ‖y‖ ^ (2 : ℝ) = ∑' i, ‖w i * x i‖ ^ (2 : ℝ) := by
          simpa [y] using lp.norm_rpow_eq_tsum h2 y
        have hx_eq : ‖x‖ ^ (2 : ℝ) = ∑' i, ‖x i‖ ^ (2 : ℝ) := by
          simpa using lp.norm_rpow_eq_tsum h2 x
        rw [hy_eq, Real.mul_rpow hC0 (norm_nonneg x), hx_eq, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun i ↦ ?_) hwx (hx.mul_left (C ^ (2 : ℝ)))
        have hle : ‖w i * x i‖ ≤ C * ‖x i‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
        calc
          ‖w i * x i‖ ^ (2 : ℝ) ≤ (C * ‖x i‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
          _ = C ^ (2 : ℝ) * ‖x i‖ ^ (2 : ℝ) := Real.mul_rpow hC0 (norm_nonneg _)
      have hsq2 : ‖y‖ ^ (2 : ℕ) ≤ (C * ‖x‖) ^ (2 : ℕ) := by
        simpa only [Real.rpow_two] using hsq
      change ‖y‖ ≤ C * ‖x‖
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hsq2
        (pow_lt_pow_left₀ hlt (mul_nonneg hC0 (norm_nonneg x)) two_ne_zero))

private noncomputable def intertwinerCoeffBound {N : ℕ} (α : ℝ) (j : Fin N → ℕ) : ℝ :=
  Real.sqrt (Real.Gamma ((N : ℝ) + (multiAbs j : ℕ) + α + 1) /
    ((multiFact j : ℝ) * Real.Gamma ((N : ℝ) + α + 1)))

private lemma norm_intertwinerCoeff_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j k : Fin N → ℕ) :
    ‖(intertwinerCoeff α n j k : ℂ)‖ ≤ intertwinerCoeffBound α j := by
  rw [Complex.norm_real, Real.norm_of_nonneg (intertwinerCoeff_pos hα n j k).le,
    intertwinerCoeffBound]
  exact intertwinerCoeff_le hN hα hn j k

/-- The bounded diagonal intertwining operator `X_j : A_α^2(𝔹_N) →L[ℂ] 𝒜_j` defined by
`X_j e_k = c_{kj} e_{nk+j}` (`similarity.tex:141`). -/
noncomputable def intertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    Complex.WeightedBallBergmanSpace N α →L[ℂ] residueSubspace hα n j :=
  let b₁ := monomialHilbertBasis (N := N) hα
  let b₂ := residueHilbertBasis hα hn j
  b₂.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagLpOp (fun k ↦ (intertwinerCoeff α n j.1 k : ℂ)) (Real.sqrt_nonneg _)
      (norm_intertwinerCoeff_le hN hα hn j.1)).comp
      b₁.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma intertwinerOp_repr {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n)
    (u : Complex.WeightedBallBergmanSpace N α) (k : Fin N → ℕ) :
    (residueHilbertBasis hα hn j).repr (intertwinerOp hN hα hn j u) k =
      (intertwinerCoeff α n j.1 k : ℂ) * (monomialHilbertBasis hα).repr u k := by
  rw [intertwinerOp]
  change (residueHilbertBasis hα hn j).repr
    ((residueHilbertBasis hα hn j).repr.symm
      (diagLpOp (fun m ↦ (intertwinerCoeff α n j.1 m : ℂ)) (Real.sqrt_nonneg _)
        (norm_intertwinerCoeff_le hN hα hn j.1)
        ((monomialHilbertBasis hα).repr u))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Action of `intertwinerOp` on the monomial orthonormal basis: `X_j e_k = c_{kj} • e_{nk+j}`
(`similarity.tex:141`). -/
theorem intertwinerOp_monomialBasisVec {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) (k : Fin N → ℕ) :
    intertwinerOp hN hα hn j (monomialBasisVec hα k) =
      (intertwinerCoeff α n j.1 k : ℂ) • residueBasisVec hα n j k := by
  apply (residueHilbertBasis hα hn j).repr.injective
  ext m
  rw [intertwinerOp_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← monomialHilbertBasis_apply hα k, (monomialHilbertBasis hα).repr_self k,
    ← residueHilbertBasis_apply hα hn j k, (residueHilbertBasis hα hn j).repr_self k]
  by_cases hmk : m = k
  · subst hmk; simp [lp.single_apply]
  · simp [lp.single_apply, hmk]

/-- The intertwining identity `X_j M_z = M_j X_j` (`similarity.tex:145-154`). -/
theorem intertwinerOp_comp_mulZOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    (intertwinerOp hN hα hn j).comp (mulZOp N α) =
      (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j) := by
  have heq_basis : ∀ k : Fin N → ℕ,
      intertwinerOp hN hα hn j (mulZOp N α (monomialBasisVec hα k)) =
        restrictedMulOp hα n j (intertwinerOp hN hα hn j (monomialBasisVec hα k)) := by
    intro k
    rw [mulZOp_monomialBasisVec hα k, map_smul, intertwinerOp_monomialBasisVec hN hα hn j,
      intertwinerOp_monomialBasisVec hN hα hn j, map_smul,
      restrictedMulOp_residueBasisVec hα n j k, smul_smul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [intertwinerCoeff_def, intertwinerCoeff_def]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hk0 : (0 : ℝ) ≤ ((multiAbs k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk10 : (0 : ℝ) ≤ ((multiAbs (k + oneMultiIndex N) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ ((multiAbs j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnkj0 : (0 : ℝ) ≤ ((multiAbs (multiAddMul n k j.1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hnk1j0 : (0 : ℝ) ≤ ((multiAbs (multiAddMul n (k + oneMultiIndex N) j.1) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hGk : 0 < Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hGk1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs (k + oneMultiIndex N) : ℕ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hGj : 0 < Real.Gamma ((N : ℝ) + (multiAbs j.1 : ℕ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hGnkj : 0 < Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j.1) : ℕ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hGnk1j : 0 < Real.Gamma ((N : ℝ) +
        (multiAbs (multiAddMul n (k + oneMultiIndex N) j.1) : ℕ) + α + 1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hG0 : 0 < Real.Gamma ((N : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hfk : (0 : ℝ) < (multiFact k : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
    have hfk1 : (0 : ℝ) < (multiFact (k + oneMultiIndex N) : ℝ) :=
      Nat.cast_pos.mpr (multiFact_pos _)
    have hfj : (0 : ℝ) < (multiFact j.1 : ℝ) := Nat.cast_pos.mpr (multiFact_pos _)
    have hfnkj : (0 : ℝ) < (multiFact (multiAddMul n k j.1) : ℝ) :=
      Nat.cast_pos.mpr (multiFact_pos _)
    have hfnk1j : (0 : ℝ) < (multiFact (multiAddMul n (k + oneMultiIndex N) j.1) : ℝ) :=
      Nat.cast_pos.mpr (multiFact_pos _)
    have hprod_pos : (0 : ℝ) < ((∏ i : Fin N, (k i + 1) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.succ_pos (k i))
    have hlhs_nonneg : 0 ≤ ((∏ i : Fin N, (k i + 1) : ℕ) : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) /
        Real.Gamma ((N : ℝ) + (multiAbs (k + oneMultiIndex N) : ℕ) + α + 1) :=
      div_nonneg (mul_nonneg hprod_pos.le hGk.le) hGk1.le
    have hckj_nonneg : 0 ≤ ((multiFact (multiAddMul n k j.1) : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) *
        Real.Gamma ((N : ℝ) + (multiAbs j.1 : ℕ) + α + 1)) /
        ((multiFact k : ℝ) * (multiFact j.1 : ℝ) *
        Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n k j.1) : ℕ) + α + 1) *
        Real.Gamma ((N : ℝ) + α + 1)) := by
      positivity
    rw [← Real.sqrt_mul hlhs_nonneg, ← Real.sqrt_mul hckj_nonneg]
    congr 1
    have hfact_rel : (multiFact (k + oneMultiIndex N) : ℝ) =
        ((∏ i : Fin N, (k i + 1) : ℕ) : ℝ) * (multiFact k : ℝ) := by
      rw [multiFact_def, multiFact_def, ← Nat.cast_mul, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Pi.add_apply, oneMultiIndex_apply, Nat.factorial_succ]
    rw [hfact_rel]
    field_simp [hprod_pos.ne', hfk.ne', hfj.ne', hfnkj.ne',
      hGk1.ne', hGnkj.ne', hGnk1j.ne', hG0.ne']
  have hcomplete : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule hα).completeSpace_coe
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hker : Submodule.span ℂ (Set.range (monomialBasisVec (N := N) hα)) ≤
      LinearMap.ker (((intertwinerOp hN hα hn j).comp (mulZOp N α) -
        (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j)).toLinearMap) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change intertwinerOp hN hα hn j (mulZOp N α (monomialBasisVec hα k)) -
      restrictedMulOp hα n j (intertwinerOp hN hα hn j (monomialBasisVec hα k)) = 0
    exact sub_eq_zero.mpr (heq_basis k)
  have htop : (Submodule.span ℂ (Set.range (monomialBasisVec (N := N) hα))).topologicalClosure =
      ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_span_monomialBasisVec_eq_bot hα]
  have hclosed : IsClosed
      ((LinearMap.ker (((intertwinerOp hN hα hn j).comp (mulZOp N α) -
        (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j)).toLinearMap) :
        Submodule ℂ (Complex.WeightedBallBergmanSpace N α)) :
        Set (Complex.WeightedBallBergmanSpace N α)) :=
    isClosed_eq ((intertwinerOp hN hα hn j).comp (mulZOp N α) -
      (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j)).continuous continuous_const
  have hle_top : ⊤ ≤ LinearMap.ker (((intertwinerOp hN hα hn j).comp (mulZOp N α) -
      (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j)).toLinearMap) := by
    rw [← htop]
    exact Submodule.topologicalClosure_minimal _ hker hclosed
  have hu : u ∈ LinearMap.ker (((intertwinerOp hN hα hn j).comp (mulZOp N α) -
      (restrictedMulOp hα n j).comp (intertwinerOp hN hα hn j)).toLinearMap) :=
    hle_top Submodule.mem_top
  rw [LinearMap.mem_ker] at hu
  exact sub_eq_zero.mp hu

/-- `intertwinerOp` is quasi-invertible: injective with dense range (`similarity.tex:248`). -/
theorem quasiInvertible_intertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (j : RemainderIndex n) :
    QuasiInvertible (intertwinerOp hN hα hn j) := by
  rw [quasiInvertible_iff]
  constructor
  · intro u₁ u₂ hEq
    apply (monomialHilbertBasis (N := N) hα).repr.injective
    ext k
    have h2 := congr_arg (fun v : residueSubspace hα n j ↦
      (residueHilbertBasis hα hn j).repr v k) hEq
    rw [intertwinerOp_repr, intertwinerOp_repr] at h2
    have hc : (intertwinerCoeff α n j.1 k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (intertwinerCoeff_pos hα n j.1 k).ne'
    exact mul_left_cancel₀ hc h2
  · rw [DenseRange]
    have hspan_le : Submodule.span ℂ (Set.range (residueBasisVec hα n j)) ≤
        LinearMap.range (intertwinerOp hN hα hn j).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨((intertwinerCoeff α n j.1 k)⁻¹ : ℂ) • monomialBasisVec hα k, ?_⟩
      change intertwinerOp hN hα hn j (((intertwinerCoeff α n j.1 k)⁻¹ : ℂ) •
        monomialBasisVec hα k) = residueBasisVec hα n j k
      rw [map_smul, intertwinerOp_monomialBasisVec hN hα hn j k, smul_smul]
      have hc : (intertwinerCoeff α n j.1 k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (intertwinerCoeff_pos hα n j.1 k).ne'
      rw [inv_mul_cancel₀ hc, one_smul]
    have htop : (Submodule.span ℂ (Set.range (residueBasisVec hα n j))).topologicalClosure = ⊤ := by
      have hd := (residueHilbertBasis hα hn j).dense_span
      have hrange : Set.range (residueHilbertBasis hα hn j) =
          Set.range (residueBasisVec hα n j) := by
        ext x
        simp [residueHilbertBasis_apply]
      rwa [hrange] at hd
    have hcl_top : (LinearMap.range (intertwinerOp hN hα hn j).toLinearMap).topologicalClosure =
        ⊤ :=
      top_unique (htop ▸ Submodule.topologicalClosure_mono hspan_le)
    rw [dense_iff_closure_eq]
    have hset : closure (Set.range (intertwinerOp hN hα hn j)) =
        ((LinearMap.range (intertwinerOp hN hα hn j).toLinearMap).topologicalClosure :
          Set (residueSubspace hα n j)) := by
      rw [Submodule.topologicalClosure_coe]
      rfl
    rw [hset, hcl_top, Submodule.top_coe]

/-- The global one-sided bounded intertwiner `Y : ⨁_1^{∏ n_i} A_α^2(𝔹_N) →L[ℂ] A_α^2(𝔹_N)`
assembling `{X_j}` across all remainder indices `j < n` (`similarity.tex:248`). -/
noncomputable def globalIntertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) :
    DirectSumBergmanSpace α n →L[ℂ] Complex.WeightedBallBergmanSpace N α :=
  let blockOp : DirectSumBergmanSpace α n →L[ℂ]
      PiLp 2 (fun j : RemainderIndex n ↦ residueSubspace hα n j) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦
          WithLp.toLp 2 fun j : RemainderIndex n ↦
            intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j))
        map_add' := fun f g ↦ PiLp.ext fun j ↦ (intertwinerOp hN hα hn j).map_add _ _
        map_smul' := fun c f ↦ PiLp.ext fun j ↦ (intertwinerOp hN hα hn j).map_smul _ _ }
      (∑ j : RemainderIndex n, ‖intertwinerOp hN hα hn j‖)
      (fun f ↦ by
        have hC0 : 0 ≤ ∑ j : RemainderIndex n, ‖intertwinerOp hN hα hn j‖ :=
          Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hsq : ‖(WithLp.toLp 2 fun j : RemainderIndex n ↦
            intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j)))‖ ^ 2 ≤
            ((∑ j : RemainderIndex n, ‖intertwinerOp hN hα hn j‖) * ‖f‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          have hreindex : ∑ r : Fin (∏ i : Fin N, n i),
              (∑ j : RemainderIndex n, ‖intertwinerOp hN hα hn j‖) ^ 2 *
                ‖WithLp.ofLp f r‖ ^ 2 =
              ∑ j : RemainderIndex n,
                (∑ t : RemainderIndex n, ‖intertwinerOp hN hα hn t‖) ^ 2 *
                  ‖WithLp.ofLp f (remainderIndexEquivFin n j)‖ ^ 2 :=
            (Fintype.sum_equiv (remainderIndexEquivFin n) _ _ (fun _ ↦ rfl)).symm
          rw [hreindex]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_le : ‖intertwinerOp hN hα hn j‖ ≤
              ∑ t : RemainderIndex n, ‖intertwinerOp hN hα hn t‖ :=
            Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
          have h1 : ‖intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j))‖ ≤
              (∑ t : RemainderIndex n, ‖intertwinerOp hN hα hn t‖) *
                ‖WithLp.ofLp f (remainderIndexEquivFin n j)‖ :=
            ((intertwinerOp hN hα hn j).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right hj_le (norm_nonneg _))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          simpa [mul_pow] using h2
        change ‖(WithLp.toLp 2 fun j : RemainderIndex n ↦
            intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j)))‖ ≤
          (∑ j : RemainderIndex n, ‖intertwinerOp hN hα hn j‖) * ‖f‖
        nlinarith [norm_nonneg (WithLp.toLp 2 fun j : RemainderIndex n ↦
            intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j))),
          mul_nonneg hC0 (norm_nonneg f)])
  (residueDirectSumEquiv hα hn).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp blockOp

/-- Evaluation formula for `residueDirectSumEquiv` applied to `globalIntertwinerOp`. -/
theorem residueDirectSumEquiv_globalIntertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (f : DirectSumBergmanSpace α n)
    (j : RemainderIndex n) :
    WithLp.ofLp (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f)) j =
      intertwinerOp hN hα hn j (WithLp.ofLp f (remainderIndexEquivFin n j)) := by
  rw [globalIntertwinerOp]
  change WithLp.ofLp (residueDirectSumEquiv hα hn ((residueDirectSumEquiv hα hn).symm _)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The sound one-sided global intertwining identity `M_{z^n} Y = Y (⨁_1^{∏ n_i} M_z)`
(`similarity.tex:248`). -/
theorem mulMonomialOp_comp_globalIntertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (mulMonomialOp (N := N) (α := α) n).comp (globalIntertwinerOp hN hα hn) =
      (globalIntertwinerOp hN hα hn).comp (directSumMulZOp α n) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply (residueDirectSumEquiv hα hn).injective
  refine PiLp.ext fun j ↦ ?_
  change WithLp.ofLp (residueDirectSumEquiv hα hn
    (mulMonomialOp n (globalIntertwinerOp hN hα hn f))) j =
    WithLp.ofLp (residueDirectSumEquiv hα hn
      (globalIntertwinerOp hN hα hn (directSumMulZOp α n f))) j
  rw [residueDirectSumEquiv_mulMonomialOp hα hn, piLpDirectSumOp_apply,
    residueDirectSumEquiv_globalIntertwinerOp hN hα hn,
    residueDirectSumEquiv_globalIntertwinerOp hN hα hn, directSumMulZOp_apply]
  have hcomp := congr_arg
    (fun T : Complex.WeightedBallBergmanSpace N α →L[ℂ] residueSubspace hα n j ↦
      T (WithLp.ofLp f (remainderIndexEquivFin n j)))
    (intertwinerOp_comp_mulZOp hN hα hn j)
  exact hcomp.symm

/-- The global one-sided intertwiner `Y = globalIntertwinerOp hN hα hn` is quasi-invertible
(`similarity.tex:248`). -/
theorem quasiInvertible_globalIntertwinerOp {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) :
    QuasiInvertible (globalIntertwinerOp hN hα hn) := by
  rw [quasiInvertible_iff]
  constructor
  · intro f₁ f₂ hEq
    refine PiLp.ext fun r ↦ ?_
    let j : RemainderIndex n := (remainderIndexEquivFin n).symm r
    have hcomp := congr_arg
      (fun u : Complex.WeightedBallBergmanSpace N α ↦
        WithLp.ofLp (residueDirectSumEquiv hα hn u) j) hEq
    rw [residueDirectSumEquiv_globalIntertwinerOp hN hα hn,
      residueDirectSumEquiv_globalIntertwinerOp hN hα hn] at hcomp
    have hinj := (quasiInvertible_iff _).mp (quasiInvertible_intertwinerOp hN hα hn j)
    have hfr := hinj.1 hcomp
    simpa [j] using hfr
  · rw [DenseRange]
    rw [Metric.dense_iff]
    intro u ε hε
    let w := residueDirectSumEquiv hα hn u
    have hcard_pos : (0 : ℝ) < (Fintype.card (RemainderIndex n) : ℝ) := by
      rw [card_remainderIndex]
      exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ hn i)
    set δ : ℝ := ε / (2 * Real.sqrt (Fintype.card (RemainderIndex n) : ℝ)) with hδ_def
    have hδ_pos : 0 < δ := by positivity
    have hchoose : ∀ j : RemainderIndex n,
        ∃ x : Complex.WeightedBallBergmanSpace N α,
          dist (intertwinerOp hN hα hn j x) (WithLp.ofLp w j) < δ := by
      intro j
      have hdense := ((quasiInvertible_iff _).mp (quasiInvertible_intertwinerOp hN hα hn j)).2
      rw [DenseRange, Metric.dense_iff] at hdense
      rcases hdense (WithLp.ofLp w j) δ hδ_pos with ⟨y, hy_dist, hy_mem⟩
      rcases hy_mem with ⟨x, rfl⟩
      exact ⟨x, by simpa [dist_comm] using hy_dist⟩
    choose g hg using hchoose
    let f : DirectSumBergmanSpace α n :=
      WithLp.toLp 2 fun r ↦ g ((remainderIndexEquivFin n).symm r)
    refine ⟨globalIntertwinerOp hN hα hn f, ?_, ⟨f, rfl⟩⟩
    rw [Metric.mem_ball]
    have hdist_eq : dist (globalIntertwinerOp hN hα hn f) u =
        dist (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f)) w :=
      ((residueDirectSumEquiv hα hn).isometry.dist_eq _ _).symm
    rw [hdist_eq, dist_eq_norm]
    have hsq : ‖residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f) - w‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm_le : ∀ j : RemainderIndex n,
          ‖WithLp.ofLp (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f) - w) j‖ ^ 2 ≤
            δ ^ 2 := by
        intro j
        have hj_eq : WithLp.ofLp
            (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f) - w) j =
            intertwinerOp hN hα hn j (g j) - WithLp.ofLp w j := by
          change WithLp.ofLp (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f)) j -
            WithLp.ofLp w j = _
          rw [residueDirectSumEquiv_globalIntertwinerOp hN hα hn]
          simp [f]
        rw [hj_eq, ← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg (hg j).le 2
      calc
        ∑ j : RemainderIndex n,
            ‖WithLp.ofLp (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f) - w) j‖ ^ 2
          ≤ ∑ _j : RemainderIndex n, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm_le j
        _ = (Fintype.card (RemainderIndex n) : ℝ) * δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ε ^ 2 / 4 := by
            rw [hδ_def, div_pow, mul_pow, Real.sq_sqrt hcard_pos.le]
            field_simp [hcard_pos.ne']
            ring
        _ < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (residueDirectSumEquiv hα hn (globalIntertwinerOp hN hα hn f) - w), hε]

end IntertwinerOperators

/-! ### Vanishing of `c_{kj}`, Non-Invertibility of `X_j`, and Unboundedness of `Y_j` -/

section UnboundedInverse

private lemma central_binom_ratio_le_two_thirds_pow (t : ℕ) :
    (((2 * t).factorial : ℝ) ^ 2) / ((t.factorial : ℝ) * ((3 * t).factorial : ℝ)) ≤
      ((2 : ℝ) / 3) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hfac2 : (2 * (t + 1)).factorial = (2 * t + 2) * (2 * t + 1) * (2 * t).factorial := by
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ, mul_assoc]
    have hfac3 : (3 * (t + 1)).factorial =
        (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * (3 * t).factorial := by
      rw [show 3 * (t + 1) = (3 * t + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * t + 2 = (3 * t + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have hratio : (((2 * (t + 1)).factorial : ℝ) ^ 2) /
        (((t + 1).factorial : ℝ) * ((3 * (t + 1)).factorial : ℝ)) =
        ((4 * (2 * (t : ℝ) + 1) ^ 2) / (3 * (3 * (t : ℝ) + 2) * (3 * (t : ℝ) + 1))) *
        ((((2 * t).factorial : ℝ) ^ 2) / ((t.factorial : ℝ) * ((3 * t).factorial : ℝ))) := by
      rw [hfac2, hfac3, Nat.factorial_succ]
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have hf1 : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hf3 : ((3 * t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hf1, hf3]
      ring
    rw [hratio]
    rw [pow_succ' ((2 : ℝ) / 3) t]
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hden_pos : (0 : ℝ) < 3 * (3 * (t : ℝ) + 2) * (3 * (t : ℝ) + 1) := by positivity
    have hstep_le : (4 * (2 * (t : ℝ) + 1) ^ 2) /
        (3 * (3 * (t : ℝ) + 2) * (3 * (t : ℝ) + 1)) ≤ (2 : ℝ) / 3 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hprev_nonneg : 0 ≤ (((2 * t).factorial : ℝ) ^ 2) /
        ((t.factorial : ℝ) * ((3 * t).factorial : ℝ)) := by positivity
    exact mul_le_mul hstep_le ih hprev_nonneg (by norm_num)

/-- Under the standing hypotheses `N ≥ 2`, `α > -1`, `∀ i, 1 ≤ n i`, and `∃ i, 2 ≤ n i`,
there exists a sequence of multi-indices `k(t)` with `|k(t)| → ∞` along which `c_{k(t), j} → 0`
(`similarity.tex:155-244`). -/
theorem exists_seq_tendsto_intertwinerCoeff_zero {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) (j : RemainderIndex n) :
    ∃ k : ℕ → (Fin N → ℕ),
      Tendsto (fun t ↦ multiAbs (k t)) atTop atTop ∧
      Tendsto (fun t ↦ intertwinerCoeff α n j.1 (k t)) atTop (nhds 0) := by
  rcases hn_two with ⟨i₀, hi₀⟩
  have hex_i1 : ∃ i₁ : Fin N, i₁ ≠ i₀ := by
    by_cases h0 : i₀.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hval : (1 : ℕ) = i₀.1 := congr_arg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
      have hval : (0 : ℕ) = i₀.1 := congr_arg Fin.val h
      omega
  rcases hex_i1 with ⟨i₁, hi₁⟩
  let k : ℕ → (Fin N → ℕ) := fun t i ↦ if i = i₀ ∨ i = i₁ then t else 0
  let b : ℕ → (Fin N → ℕ) := fun t i ↦ if i = i₀ then 2 * t else if i = i₁ then t else 0
  have hk_abs : ∀ t, multiAbs (k t) = 2 * t := fun t ↦ by
    rw [multiAbs_def]
    have hsplit : ∑ i : Fin N, k t i = ∑ i ∈ ({i₀, i₁} : Finset (Fin N)), k t i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [k, hi.1, hi.2]
    rw [hsplit, Finset.sum_pair hi₁.symm]
    simp [k, two_mul]
  have hk_fact : ∀ t, multiFact (k t) = t.factorial * t.factorial := fun t ↦ by
    rw [multiFact_def]
    have hsplit : ∏ i : Fin N, (k t i).factorial =
        ∏ i ∈ ({i₀, i₁} : Finset (Fin N)), (k t i).factorial := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [k, hi.1, hi.2]
    rw [hsplit, Finset.prod_pair hi₁.symm]
    simp [k]
  have hb_abs : ∀ t, multiAbs (b t) = 3 * t := fun t ↦ by
    rw [multiAbs_def]
    have hsplit : ∑ i : Fin N, b t i = ∑ i ∈ ({i₀, i₁} : Finset (Fin N)), b t i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [b, hi.1, hi.2]
    rw [hsplit, Finset.sum_pair hi₁.symm]
    simp [b, hi₁]
    omega
  have hb_fact : ∀ t, multiFact (b t) = (2 * t).factorial * t.factorial := fun t ↦ by
    rw [multiFact_def]
    have hsplit : ∏ i : Fin N, (b t i).factorial =
        ∏ i ∈ ({i₀, i₁} : Finset (Fin N)), (b t i).factorial := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [b, hi.1, hi.2]
    rw [hsplit, Finset.prod_pair hi₁.symm]
    simp [b, hi₁]
  have hb_le : ∀ t i, b t i ≤ multiAddMul n (k t) j.1 i := fun t i ↦ by
    rw [multiAddMul_apply]
    by_cases h0 : i = i₀
    · rw [h0]
      simp only [b, k, ↓reduceIte, true_or]
      have hmul : 2 * t ≤ n i₀ * t := Nat.mul_le_mul_right t hi₀
      omega
    · by_cases h1 : i = i₁
      · rw [h1]
        simp only [b, k, hi₁, ↓reduceIte, or_true]
        have hmul : t ≤ n i₁ * t := Nat.le_mul_of_pos_left t (hn_pos i₁)
        omega
      · simp [b, h0, h1]
  refine ⟨k, ?_, ?_⟩
  · simp_rw [hk_abs]
    rw [Filter.tendsto_atTop_atTop]
    intro M
    exact ⟨M, fun t ht ↦ by omega⟩
  · set B : ℝ := Real.Gamma ((N : ℝ) + (multiAbs j.1 : ℕ) + α + 1) /
      ((multiFact j.1 : ℝ) * Real.Gamma ((N : ℝ) + α + 1)) with hB_def
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hj0 : (0 : ℝ) ≤ ((multiAbs j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB_nonneg : 0 ≤ B := by
      have hG1 : 0 < Real.Gamma ((N : ℝ) + (multiAbs j.1 : ℕ) + α + 1) :=
        Real.Gamma_pos_of_pos (by linarith)
      have hG2 : 0 < Real.Gamma ((N : ℝ) + α + 1) := Real.Gamma_pos_of_pos (by linarith)
      have hf : (0 : ℝ) < (multiFact j.1 : ℝ) := Nat.cast_pos.mpr (multiFact_pos j.1)
      positivity
    have hbound : ∀ t : ℕ, intertwinerCoeff α n j.1 (k t) ≤ Real.sqrt (B * ((2 : ℝ) / 3) ^ t) := by
      intro t
      refine Real.le_sqrt_of_sq_le ?_
      rw [intertwinerCoeff_sq_factor hα n j.1 (k t)]
      have hle_coord : ∀ i : Fin N, k t i ≤ multiAddMul n (k t) j.1 i := fun i ↦ by
        rw [multiAddMul_apply]
        have hmul : k t i ≤ n i * k t i := Nat.le_mul_of_pos_left _ (hn_pos i)
        omega
      have habs_le : multiAbs (k t) ≤ multiAbs (multiAddMul n (k t) j.1) := by
        rw [multiAbs_def, multiAbs_def]
        exact Finset.sum_le_sum fun i _ ↦ hle_coord i
      have hI1_le : (((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs (k t) : ℕ) + α + 1)) /
          (((multiAbs (k t)).factorial : ℝ) *
          Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n (k t) j.1) : ℕ) + α + 1)) ≤ 1 := by
        have h1 := factorial_gamma_ratio_le_one habs_le (c := (N : ℝ) + α) (by linarith)
        have heq1 : ((multiAbs (k t) : ℕ) : ℝ) + ((N : ℝ) + α) + 1 =
            (N : ℝ) + ((multiAbs (k t) : ℕ) : ℝ) + α + 1 := by ring
        have heq2 : ((multiAbs (multiAddMul n (k t) j.1) : ℕ) : ℝ) + ((N : ℝ) + α) + 1 =
            (N : ℝ) + ((multiAbs (multiAddMul n (k t) j.1) : ℕ) : ℝ) + α + 1 := by ring
        simpa [heq1, heq2] using h1
      have hI2_le : ((multiFact (multiAddMul n (k t) j.1) : ℝ) *
          ((multiAbs (k t)).factorial : ℝ)) /
          (((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) * (multiFact (k t) : ℝ)) ≤
          ((2 : ℝ) / 3) ^ t := by
        have hanti := multinomial_inv_antitone (hb_le t)
        have hI2_eq : ((multiFact (multiAddMul n (k t) j.1) : ℝ) *
            ((multiAbs (k t)).factorial : ℝ)) /
            (((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) * (multiFact (k t) : ℝ)) =
            ((multiFact (multiAddMul n (k t) j.1) : ℝ) /
              ((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ)) *
            (((multiAbs (k t)).factorial : ℝ) / (multiFact (k t) : ℝ)) := by
          ring
        rw [hI2_eq]
        have hstep1 : ((multiFact (multiAddMul n (k t) j.1) : ℝ) /
              ((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ)) *
            (((multiAbs (k t)).factorial : ℝ) / (multiFact (k t) : ℝ)) ≤
            ((multiFact (b t) : ℝ) / ((multiAbs (b t)).factorial : ℝ)) *
            (((multiAbs (k t)).factorial : ℝ) / (multiFact (k t) : ℝ)) :=
          mul_le_mul_of_nonneg_right hanti (by positivity)
        have hstep2 : ((multiFact (b t) : ℝ) / ((multiAbs (b t)).factorial : ℝ)) *
            (((multiAbs (k t)).factorial : ℝ) / (multiFact (k t) : ℝ)) =
            (((2 * t).factorial : ℝ) ^ 2) / ((t.factorial : ℝ) * ((3 * t).factorial : ℝ)) := by
          rw [hb_fact t, hb_abs t, hk_fact t, hk_abs t, Nat.cast_mul, Nat.cast_mul]
          have hft : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          have hf3 : ((3 * t).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hft, hf3]
        exact hstep1.trans (hstep2.le.trans (central_binom_ratio_le_two_thirds_pow t))
      have hI2_nonneg : 0 ≤ ((multiFact (multiAddMul n (k t) j.1) : ℝ) *
          ((multiAbs (k t)).factorial : ℝ)) /
          (((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) * (multiFact (k t) : ℝ)) := by
        positivity
      calc
        B * ((((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) *
              Real.Gamma ((N : ℝ) + (multiAbs (k t) : ℕ) + α + 1)) /
              (((multiAbs (k t)).factorial : ℝ) *
              Real.Gamma ((N : ℝ) + (multiAbs (multiAddMul n (k t) j.1) : ℕ) + α + 1))) *
            (((multiFact (multiAddMul n (k t) j.1) : ℝ) * ((multiAbs (k t)).factorial : ℝ)) /
              (((multiAbs (multiAddMul n (k t) j.1)).factorial : ℝ) * (multiFact (k t) : ℝ)))
          ≤ (B * 1) * ((2 : ℝ) / 3) ^ t := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hI1_le hB_nonneg) hI2_le hI2_nonneg
              (mul_nonneg hB_nonneg zero_le_one)
        _ = B * ((2 : ℝ) / 3) ^ t := by ring
    have htend_rhs : Tendsto (fun t : ℕ ↦ Real.sqrt (B * ((2 : ℝ) / 3) ^ t)) atTop (nhds 0) := by
      have hpow : Tendsto (fun t : ℕ ↦ ((2 : ℝ) / 3) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul : Tendsto (fun t : ℕ ↦ B * ((2 : ℝ) / 3) ^ t) atTop (nhds (B * 0)) :=
        hpow.const_mul B
      rw [mul_zero] at hmul
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hmul
    exact squeeze_zero (fun t ↦ (intertwinerCoeff_pos hα n j.1 (k t)).le) hbound htend_rhs

/-- `intertwinerOp` (`X_j`) is not left-invertible in `ℒ(A_α^2(𝔹_N), 𝒜_j)` (hence not invertible),
matching `similarity.tex:244`. -/
theorem not_exists_leftInverse_intertwinerOp {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) (j : RemainderIndex n) :
    ¬ ∃ Z : residueSubspace hα n j →L[ℂ] Complex.WeightedBallBergmanSpace N α,
        Z.comp (intertwinerOp (by omega) hα hn_pos j) = ContinuousLinearMap.id ℂ _ := by
  rintro ⟨Z, hZ⟩
  rcases exists_seq_tendsto_intertwinerCoeff_zero hN hα hn_pos hn_two j with ⟨k, _habs, hlim⟩
  have h1_le : ∀ t : ℕ, (1 : ℝ) ≤ ‖Z‖ * intertwinerCoeff α n j.1 (k t) := fun t ↦ by
    have hZt := congr_arg
      (fun T : Complex.WeightedBallBergmanSpace N α →L[ℂ] Complex.WeightedBallBergmanSpace N α ↦
        T (monomialBasisVec hα (k t))) hZ
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hZt
    rw [intertwinerOp_monomialBasisVec (by omega) hα hn_pos j (k t), map_smul] at hZt
    have hnorm_e : ‖monomialBasisVec hα (k t)‖ = 1 :=
      (orthonormal_monomialBasisVec hα).1 (k t)
    have hnorm_r : ‖residueBasisVec hα n j (k t)‖ = 1 :=
      (orthonormal_residueBasisVec hα hn_pos j).1 (k t)
    calc
      (1 : ℝ) = ‖monomialBasisVec hα (k t)‖ := hnorm_e.symm
      _ = ‖(intertwinerCoeff α n j.1 (k t) : ℂ) • Z (residueBasisVec hα n j (k t))‖ := by
          rw [hZt]
      _ = ‖(intertwinerCoeff α n j.1 (k t) : ℂ)‖ * ‖Z (residueBasisVec hα n j (k t))‖ :=
          norm_smul _ _
      _ = intertwinerCoeff α n j.1 (k t) * ‖Z (residueBasisVec hα n j (k t))‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (intertwinerCoeff_pos hα n j.1 (k t)).le]
      _ ≤ intertwinerCoeff α n j.1 (k t) * (‖Z‖ * ‖residueBasisVec hα n j (k t)‖) :=
          mul_le_mul_of_nonneg_left (Z.le_opNorm _) (intertwinerCoeff_pos hα n j.1 (k t)).le
      _ = ‖Z‖ * intertwinerCoeff α n j.1 (k t) := by rw [hnorm_r, mul_one, mul_comm]
  have htend : Tendsto (fun t ↦ ‖Z‖ * intertwinerCoeff α n j.1 (k t)) atTop (nhds 0) := by
    simpa [mul_zero] using hlim.const_mul ‖Z‖
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall h1_le)
  norm_num at hle

/-- Exact breakdown of `similarity.tex:246`: there is no bounded linear operator
`Y_j : 𝒜_j →L[ℂ] A_α^2(𝔹_N)` satisfying `Y_j e_{nk+j} = c_{kj}⁻¹ e_k` for all `k ∈ ℕ^N`,
because the diagonal entries `b_{kj} = c_{kj}⁻¹` are unbounded. -/
theorem not_exists_bounded_reverseIntertwiner {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : -1 < α)
    {n : Fin N → ℕ} (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∃ i, 2 ≤ n i) (j : RemainderIndex n) :
    ¬ ∃ Y : residueSubspace hα n j →L[ℂ] Complex.WeightedBallBergmanSpace N α,
        ∀ k : Fin N → ℕ,
          Y (residueBasisVec hα n j k) =
            ((intertwinerCoeff α n j.1 k)⁻¹ : ℂ) • monomialBasisVec hα k := by
  rintro ⟨Y, hY⟩
  rcases exists_seq_tendsto_intertwinerCoeff_zero hN hα hn_pos hn_two j with ⟨k, _habs, hlim⟩
  have h1_le : ∀ t : ℕ, (1 : ℝ) ≤ ‖Y‖ * intertwinerCoeff α n j.1 (k t) := fun t ↦ by
    have hc_pos : 0 < intertwinerCoeff α n j.1 (k t) := intertwinerCoeff_pos hα n j.1 (k t)
    have hnorm_e : ‖monomialBasisVec hα (k t)‖ = 1 :=
      (orthonormal_monomialBasisVec hα).1 (k t)
    have hnorm_r : ‖residueBasisVec hα n j (k t)‖ = 1 :=
      (orthonormal_residueBasisVec hα hn_pos j).1 (k t)
    have hinv_le : (intertwinerCoeff α n j.1 (k t))⁻¹ ≤ ‖Y‖ := by
      calc
        (intertwinerCoeff α n j.1 (k t))⁻¹
          = ‖((intertwinerCoeff α n j.1 (k t))⁻¹ : ℂ) • monomialBasisVec hα (k t)‖ := by
            rw [norm_smul, hnorm_e, mul_one, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hc_pos.le]
        _ = ‖Y (residueBasisVec hα n j (k t))‖ := by rw [hY (k t)]
        _ ≤ ‖Y‖ * ‖residueBasisVec hα n j (k t)‖ := Y.le_opNorm _
        _ = ‖Y‖ := by rw [hnorm_r, mul_one]
    have hmul := mul_le_mul_of_nonneg_right hinv_le hc_pos.le
    rwa [inv_mul_cancel₀ hc_pos.ne'] at hmul
  have htend : Tendsto (fun t ↦ ‖Y‖ * intertwinerCoeff α n j.1 (k t)) atTop (nhds 0) := by
    simpa [mul_zero] using hlim.const_mul ‖Y‖
  have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto htend (Eventually.of_forall h1_le)
  norm_num at hle

end UnboundedInverse

end Papers.arxiv_2102_03576
