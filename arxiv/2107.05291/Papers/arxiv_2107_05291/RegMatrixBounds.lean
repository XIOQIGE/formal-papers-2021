module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.MatrixRecursions

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Regularization Matrix Decomposition, Integral Bounds, and SGN Eigenvalue Bounds

Regularization matrix spectrum and decay bounds for *A stochastic Gauss-Newton algorithm for
regularized semi-discrete optimal transport* (`arXiv:2107.05291`):

1. **Exact diagonal decomposition (`\eqref{eq:DecRn}`)**: `sgnRegMatrix_eq_diagonal` and
   `sgnRegMatrix_mul_J`, showing coordinates `j < J - 1` receive `∑_{m=1}^p m^(-β)` while
   coordinate `J - 1` receives `∑_{m=1}^p (m + 1)^(-β)`.
2. **Integral comparison bounds**: `sum_Icc_rpow_neg_le`, `le_sum_Icc_rpow_neg`,
   `sum_Icc_succ_rpow_neg_le`, `le_sum_Icc_succ_rpow_neg`, and regularization eigenvalue bounds
   `eigMin_sgnRegMatrix_ge`, `eigMax_sgnRegMatrix_le`, `eigMax_sgnRegMatrix_le_rpow`.
3. **SGN inverse matrix eigenvalue bounds (`\eqref{eq:boundlambda_SnSGN_max}`,
   `\eqref{eq:boundlambda_SnSGN_min}`)**: sharp and paper-form bounds `eigMax_sgnS_inv_le_sharp`,
   `eigMax_sgnS_inv_le`, `eigMin_sgnS_inv_ge_sharp`, `eigMin_sgnS_inv_ge`.
4. **Sublinear decay bound (`\eqref{eq:ratemajRn}`)**: `norm_inv_smul_sgnRegMatrix_le` in `ℓ²`
   operator norm and `frobenius_norm_inv_smul_sgnRegMatrix_le` in Frobenius norm.

## Main declarations

* `Papers.arxiv_2107_05291.sgnRegMatrix_eq_diagonal`, `sgnRegMatrix_mul_J`, `sgnRegMatrix_mono`.
* `Papers.arxiv_2107_05291.sum_Icc_rpow_neg_le`, `le_sum_Icc_rpow_neg`,
  `sum_Icc_succ_rpow_neg_le`, `le_sum_Icc_succ_rpow_neg`.
* `Papers.arxiv_2107_05291.eigMin_sgnRegMatrix_mul_J_ge`, `eigMin_sgnRegMatrix_ge`,
  `eigMax_sgnRegMatrix_le`, `eigMax_sgnRegMatrix_le_rpow`.
* `Papers.arxiv_2107_05291.eigMin_sgnS_ge`, `eigMax_sgnS_inv_le_sharp`, `eigMax_sgnS_inv_le`,
  `eigMax_sgnS_le`, `eigMin_sgnS_inv_ge_sharp`, `eigMin_sgnS_inv_ge`.
* `Papers.arxiv_2107_05291.norm_inv_smul_sgnRegMatrix_le`,
  `frobenius_norm_inv_smul_sgnRegMatrix_le`.

## Source correspondence

* Section 4.1 (``): `sgnRegMatrix_mul_J`.
* Section 6.2 (``): `norm_inv_smul_sgnRegMatrix_le`,
  `frobenius_norm_inv_smul_sgnRegMatrix_le`.
* Appendix B (``, ``):
  `eigMax_sgnS_inv_le`, `eigMin_sgnS_inv_ge_sharp`, `eigMin_sgnS_inv_ge`.

## Formalization Notes

* Formula `\eqref{eq:DecRn}` omits the `(m + 1)^(-β)` index shift on coordinate `J - 1` caused by
  `⌊k / J⌋` jumping at `k = m * J`; `sgnRegMatrix_mul_J` proves the exact identity.
* Formula `\eqref{eq:boundlambda_SnSGN_min}` drops `+ 1` inside `(n / J)^(1 - β)`;
  `eigMin_sgnS_inv_ge_sharp` and `eigMin_sgnS_inv_ge` prove the corrected bounds.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2107_05291

/-! ### 1. Regularization Decomposition (`\eqref{eq:DecRn}`) and Monotonicity -/

section RegularizationDecompositionAndBounds

variable {J : ℕ}

private lemma sgnRegTerm_eq_diagonal (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    (γ β : ℝ) (k : ℕ) :
    sgnRegTerm J ν γ β k = Matrix.diagonal (Pi.single (sgnEll J k hJ)
      (γ * ν (sgnEll J k hJ) * (1 + ((k / J : ℕ) : ℝ)) ^ (-β))) := by
  rw [sgnRegTerm_def, sgnZ_def]; simp only [hJ, ↓reduceDIte]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, WithLp.ofLp_smul, Pi.smul_apply,
    PiLp.ofLp_single, Pi.single_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = sgnEll J k hJ
    · subst hi; simp only [ite_true, mul_one, Real.mul_self_sqrt (hν _)]; ring
    · simp [hi]
  · by_cases hi : i = sgnEll J k hJ <;> by_cases hj : j = sgnEll J k hJ
    · exact (hij (hi.trans hj.symm)).elim
    · simp [hij, hj]
    · simp [hij, hi]
    · simp [hij, hi]

/-- General diagonal form of `sgnRegMatrix J ν γ β n`. -/
theorem sgnRegMatrix_eq_diagonal (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    (γ β : ℝ) (n : ℕ) :
    sgnRegMatrix J ν γ β n = Matrix.diagonal (fun j : Fin J ↦
      γ * ν j * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β)) := by
  rw [sgnRegMatrix_def]
  simp_rw [sgnRegTerm_eq_diagonal hJ hν γ β]
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Pi.single_apply, ← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (Finset.Icc 1 n).filter (fun k ↦ i = sgnEll J k hJ) =
        (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = i) := by
      congr 1; ext k; exact eq_comm
    rw [hfilt]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  · simp [hij]

private lemma mem_Icc_block_div_lt {J p k : ℕ} (hJ : 0 < J) (hk1 : 1 ≤ k) (hk2 : k ≤ p * J) :
    (k - 1) / J < p := by
  have hlt : k - 1 < p * J := by omega
  exact (Nat.div_lt_iff_lt_mul hJ).mpr hlt

private lemma block_coord_eq {J k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hm₁ : (k₁ - 1) % J = (k₂ - 1) % J) (hd : (k₁ - 1) / J = (k₂ - 1) / J) : k₁ = k₂ := by
  have h1 := Nat.div_add_mod (k₁ - 1) J
  have h2 := Nat.div_add_mod (k₂ - 1) J
  have heq : k₁ - 1 = k₂ - 1 := by
    calc k₁ - 1 = J * ((k₁ - 1) / J) + (k₁ - 1) % J := h1.symm
      _ = J * ((k₂ - 1) / J) + (k₂ - 1) % J := by rw [hd, hm₁]
      _ = k₂ - 1 := h2
  omega

private lemma block_mem_Icc_le {J p m : ℕ} (j : Fin J) (hm1 : 1 ≤ m) (hm : m ≤ p) :
    (m - 1) * J + j.val + 1 ≤ p * J := by
  have hjlt := j.isLt
  have hp1 : 1 ≤ p := hm1.trans hm
  have h1 : (m - 1) * J ≤ (p - 1) * J := Nat.mul_le_mul_right J (by omega)
  have h2 : (p - 1) * J + J = p * J := by
    rcases p with _ | p
    · omega
    · simp [Nat.succ_mul]
  omega

private lemma sum_filter_sgnEll_mul_J (hJ : 0 < J) (β : ℝ) (p : ℕ) (j : Fin J) :
    ∑ k ∈ (Finset.Icc 1 (p * J)).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) =
      if (j : ℕ) < J - 1
        then ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β)
        else ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) := by
  have hjlt := j.isLt
  split_ifs with hlt
  · refine Finset.sum_bij (fun k _ ↦ (k - 1) / J + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),
        Nat.succ_le_of_lt (mem_Icc_block_div_lt hJ hk.1.1 hk.1.2)⟩
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have hm₁ : (k₁ - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk₁.2
      have hm₂ : (k₂ - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk₂.2
      exact block_coord_eq hk₁.1.1 hk₂.1.1 (hm₁.trans hm₂.symm) (by omega)
    · intro m hm; rw [Finset.mem_Icc] at hm
      refine ⟨(m - 1) * J + j.val + 1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, block_mem_Icc_le j hm.1 hm.2⟩, Fin.ext ?_⟩
        simp only [sgnEll_def]
        rw [Nat.add_sub_cancel, show (m - 1) * J + j.val = j.val + J * (m - 1) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlt]
      · rw [Nat.add_sub_cancel, show (m - 1) * J + j.val = j.val + J * (m - 1) by ring,
          Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hjlt, zero_add]; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hm : (k - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk.2
      have hk_eq : k = J * ((k - 1) / J) + (j.val + 1) := by
        have := Nat.div_add_mod (k - 1) J; have := hk.1.1; omega
      have hq_div : (j.val + 1) / J = 0 := Nat.div_eq_of_lt (by omega)
      have hkdiv : k / J = (k - 1) / J := by
        conv_lhs => rw [hk_eq, Nat.mul_add_div hJ, hq_div, add_zero]
      rw [hkdiv]; push_cast; rw [add_comm (1 : ℝ)]
  · refine Finset.sum_bij (fun k _ ↦ (k - 1) / J + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk; rw [Finset.mem_Icc]
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),
        Nat.succ_le_of_lt (mem_Icc_block_div_lt hJ hk.1.1 hk.1.2)⟩
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have hm₁ : (k₁ - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk₁.2
      have hm₂ : (k₂ - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk₂.2
      exact block_coord_eq hk₁.1.1 hk₂.1.1 (hm₁.trans hm₂.symm) (by omega)
    · intro m hm; rw [Finset.mem_Icc] at hm
      refine ⟨(m - 1) * J + j.val + 1, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, block_mem_Icc_le j hm.1 hm.2⟩, Fin.ext ?_⟩
        simp only [sgnEll_def]
        rw [Nat.add_sub_cancel, show (m - 1) * J + j.val = j.val + J * (m - 1) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlt]
      · rw [Nat.add_sub_cancel, show (m - 1) * J + j.val = j.val + J * (m - 1) by ring,
          Nat.add_mul_div_left _ _ hJ, Nat.div_eq_of_lt hjlt, zero_add]; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
      have hm : (k - 1) % J = j.val := by simpa [sgnEll_def, Fin.ext_iff] using hk.2
      have hk_eq : k = J * ((k - 1) / J) + (j.val + 1) := by
        have := Nat.div_add_mod (k - 1) J; have := hk.1.1; omega
      have hj_eq : j.val + 1 = J := by omega
      have hkdiv : k / J = (k - 1) / J + 1 := by
        conv_lhs =>
          rw [hk_eq, hj_eq, show J * ((k - 1) / J) + J = J * ((k - 1) / J + 1) by ring,
            Nat.mul_div_right _ hJ]
      rw [hkdiv]; congr 1; norm_cast; omega

/-- **Exact `sgnRegMatrix` decomposition (`\eqref{eq:DecRn}` corrected)**: for `n = p * J`,
coordinates `j < J - 1` accumulate `∑ m ∈ Icc 1 p, m^(-β)` while coordinate `j = J - 1`
accumulates `∑ m ∈ Icc 1 p, (m + 1)^(-β)`. -/
theorem sgnRegMatrix_mul_J (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    (γ β : ℝ) (p : ℕ) :
    sgnRegMatrix J ν γ β (p * J) = Matrix.diagonal (fun j : Fin J ↦
      γ * ν j * if (j : ℕ) < J - 1
        then ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β)
        else ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β)) := by
  rw [sgnRegMatrix_eq_diagonal hJ hν γ β (p * J)]; congr 1; ext j
  rw [sum_filter_sgnEll_mul_J hJ β p j]

/-- Monotonicity of `sgnRegMatrix` in `n` when `0 ≤ γ`. -/
theorem sgnRegMatrix_mono (ν : Fin J → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) {m n : ℕ}
    (hmn : m ≤ n) : sgnRegMatrix J ν γ β m ≤ sgnRegMatrix J ν γ β n := by
  rw [Matrix.le_iff, sgnRegMatrix_def, sgnRegMatrix_def,
    ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hmn)]
  exact Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun k _ ↦ sgnRegTerm_posSemidef J hγ β k

/-! ### 2. Integral Comparison Bounds -/

private lemma rpow_neg_antitoneOn {β : ℝ} (hβ : 0 ≤ β) :
    AntitoneOn (fun x : ℝ ↦ x ^ (-β)) (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  dsimp only
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx β) (Real.rpow_le_rpow hx.le hxy hβ)

private lemma intervalIntegrable_rpow_neg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (β : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-β)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
  rw [Set.uIcc_of_le hab] at hx
  exact (Real.continuousAt_rpow_const x (-β)
    (Or.inl (lt_of_lt_of_le ha hx.1).ne')).continuousWithinAt

private lemma integral_rpow_neg_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {β : ℝ} (hβ1 : β ≠ 1) :
    ∫ x in a..b, x ^ (-β) = (b ^ (1 - β) - a ^ (1 - β)) / (1 - β) := by
  have hmem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; rintro ⟨h1, _⟩; linarith
  have hne : -β ≠ -1 := fun h ↦ hβ1 (by linarith)
  simpa [sub_eq_add_neg, add_comm] using integral_rpow (a := a) (b := b) (Or.inr ⟨hne, hmem⟩)

private lemma sum_Icc_rpow_neg_le_integral (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) {β : ℝ}
    (hβ : 0 ≤ β) :
    ∑ m ∈ Finset.Icc (a + 1) b, (m : ℝ) ^ (-β) ≤ ∫ x in (a : ℝ)..(b : ℝ), x ^ (-β) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc (a + 1) (k + 1) = insert (k + 1) (Finset.Icc (a + 1) k) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hka : (a : ℝ) ≤ k := by exact_mod_cast hk
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hapos hka
    have hkk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-β) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-β) := by
      have hi := intervalIntegrable_rpow_neg hkpos hkk1 β
      have hconst : ((k + 1 : ℕ) : ℝ) ^ (-β) =
          ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-β) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hkk1 intervalIntegrable_const hi
        fun x hx ↦ rpow_neg_antitoneOn hβ (lt_of_lt_of_le hkpos hx.1)
          (Nat.cast_pos.mpr (Nat.succ_pos k)) hx.2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_neg hapos hka β) (intervalIntegrable_rpow_neg hkpos hkk1 β)
    have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast1] at hstep hadj ⊢
    linarith [ih, hstep, hadj]

private lemma integral_le_sum_Icc_rpow_neg (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) {β : ℝ}
    (hβ : 0 ≤ β) :
    ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), x ^ (-β) ≤ ∑ m ∈ Finset.Icc a b, (m : ℝ) ^ (-β) := by
  induction b with
  | zero =>
    have ha1 : a = 1 := by omega
    subst ha1; simp
  | succ k ih =>
    by_cases hka : a ≤ k + 1
    · rw [Finset.sum_Icc_succ_top hka]
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hak : (a : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hka
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
      have hstep : ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-β) ≤
          ((k + 1 : ℕ) : ℝ) ^ (-β) := by
        have hi := intervalIntegrable_rpow_neg hk1 hk12 β
        have hconst : ((k + 1 : ℕ) : ℝ) ^ (-β) =
            ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-β) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hk12 hi intervalIntegrable_const
          fun x hx ↦ rpow_neg_antitoneOn hβ hk1 (lt_of_lt_of_le hk1 hx.1) hx.1
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rpow_neg hapos hak β) (intervalIntegrable_rpow_neg hk1 hk12 β)
      have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hcast11 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast1] at ih hstep hadj ⊢
      rw [hcast2] at hstep hadj
      rw [hcast11]
      linarith [ih hka, hstep, hadj]
    · have ha_eq : a = k + 2 := by omega
      subst ha_eq
      have hsame : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
      rw [hsame, intervalIntegral.integral_same]
      exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

/-- Integral comparison upper bound `∑_{m=1}^p m^(-β) ≤ p^(1-β) / (1 - β)` for `0 ≤ β < 1`. -/
theorem sum_Icc_rpow_neg_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β) ≤ (p : ℝ) ^ (1 - β) / (1 - β) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  rcases p with _ | p
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.cast_zero]
    positivity
  have hp1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
  have hle := sum_Icc_rpow_neg_le_integral 1 (p + 1) le_rfl (Nat.succ_pos p) hβ0
  rw [Nat.cast_one, integral_rpow_neg_eq zero_lt_one hp1 hβ1.ne, Real.one_rpow] at hle
  have hsplit : Finset.Icc 1 (p + 1) = insert 1 (Finset.Icc 2 (p + 1)) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, Real.one_rpow]
  calc 1 + ∑ m ∈ Finset.Icc 2 (p + 1), (m : ℝ) ^ (-β)
      ≤ 1 + (((p + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by linarith
    _ = (((p + 1 : ℕ) : ℝ) ^ (1 - β) - β) / (1 - β) := by field_simp [h1mβ.ne']; ring
    _ ≤ ((p + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β) :=
        div_le_div_of_nonneg_right (sub_le_self _ hβ0) h1mβ.le

/-- Integral comparison lower bound `((p + 1)^(1 - β) - 1) / (1 - β) ≤ ∑_{m=1}^p m^(-β)`. -/
theorem le_sum_Icc_rpow_neg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    (((p + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) ≤ ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β) := by
  have hle := integral_le_sum_Icc_rpow_neg 1 p le_rfl (by omega) hβ0
  rw [Nat.cast_one, integral_rpow_neg_eq zero_lt_one (by exact_mod_cast Nat.succ_pos p) hβ1.ne,
    Real.one_rpow] at hle
  exact hle

/-- Integral comparison upper bound `∑_{m=1}^p (m + 1)^(-β) ≤ ((p + 1)^(1 - β) - 1) / (1 - β)`. -/
theorem sum_Icc_succ_rpow_neg_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
      (((p + 1 : ℕ) : ℝ) ^ (1 - β) - 1) / (1 - β) := by
  have hshift : ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) =
      ∑ k ∈ Finset.Icc 2 (p + 1), (k : ℝ) ^ (-β) :=
    Finset.sum_bij (fun m _ ↦ m + 1)
      (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift]
  have hle := sum_Icc_rpow_neg_le_integral 1 (p + 1) le_rfl (Nat.succ_pos p) hβ0
  rwa [Nat.cast_one, integral_rpow_neg_eq zero_lt_one (by exact_mod_cast Nat.succ_pos p) hβ1.ne,
    Real.one_rpow] at hle

/-- Integral comparison lower bound
`((p + 2)^(1 - β) - 2^(1 - β)) / (1 - β) ≤ ∑_{m=1}^p (m + 1)^(-β)`. -/
theorem le_sum_Icc_succ_rpow_neg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    (((p + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β) ≤
      ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) := by
  have hshift : ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) =
      ∑ k ∈ Finset.Icc 2 (p + 1), (k : ℝ) ^ (-β) :=
    Finset.sum_bij (fun m _ ↦ m + 1)
      (fun _ hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk ⊢; omega,
        by simp only [Finset.mem_Icc] at hk; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift]
  have hle := integral_le_sum_Icc_rpow_neg 2 (p + 1) (by omega) (by omega) hβ0
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have hcastp : ((p + 1 + 1 : ℕ) : ℝ) = ((p + 2 : ℕ) : ℝ) := by norm_cast
  rw [hcast2, hcastp,
    integral_rpow_neg_eq zero_lt_two (by exact_mod_cast (by omega : 2 ≤ p + 2)) hβ1.ne] at hle
  exact hle

/-! ### 3. Matrix Eigenvalue Helpers and SGN Inverse Eigenvalue Bounds -/

private lemma eigMin_mono (hJ : 0 < J) {A B : Matrix (Fin J) (Fin J) ℝ} (hAB : A ≤ B) :
    eigMin A ≤ eigMin B := by
  refine le_eigMin_of_forall hJ B fun v ↦ ?_
  have hnn := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg v.ofLp
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  have hquad : ∀ M : Matrix (Fin J) (Fin J) ℝ,
      ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M.mulVec v.ofLp := fun M ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hle_ray : ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ⟪v, B.toEuclideanLin v⟫_ℝ := by
    rw [hquad A, hquad B]; linarith
  exact (eigMin_mul_norm_sq_le A v).trans hle_ray

private lemma eigMax_mono (hJ : 0 < J) {A B : Matrix (Fin J) (Fin J) ℝ} (hAB : A ≤ B) :
    eigMax A ≤ eigMax B := by
  refine eigMax_le_of_forall hJ A fun v ↦ ?_
  have hnn := (Matrix.le_iff.mp hAB).re_dotProduct_nonneg v.ofLp
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  have hquad : ∀ M : Matrix (Fin J) (Fin J) ℝ,
      ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M.mulVec v.ofLp := fun M ↦ by
    simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hle_ray : ⟪v, A.toEuclideanLin v⟫_ℝ ≤ ⟪v, B.toEuclideanLin v⟫_ℝ := by
    rw [hquad A, hquad B]; linarith
  exact hle_ray.trans (rayleigh_le_eigMax B v)

private lemma eigMin_add_ge (hJ : 0 < J) (A B : Matrix (Fin J) (Fin J) ℝ) :
    eigMin A + eigMin B ≤ eigMin (A + B) := by
  refine le_eigMin_of_forall hJ (A + B) fun v ↦ ?_
  rw [map_add, LinearMap.add_apply, inner_add_right, add_mul]
  exact add_le_add (eigMin_mul_norm_sq_le A v) (eigMin_mul_norm_sq_le B v)

private lemma eigMax_add_le (hJ : 0 < J) (A B : Matrix (Fin J) (Fin J) ℝ) :
    eigMax (A + B) ≤ eigMax A + eigMax B := by
  refine eigMax_le_of_forall hJ (A + B) fun v ↦ ?_
  rw [map_add, LinearMap.add_apply, inner_add_right, add_mul]
  exact add_le_add (rayleigh_le_eigMax A v) (rayleigh_le_eigMax B v)

private lemma diagonal_le_smul_one {d : Fin J → ℝ} {c : ℝ} (hc : ∀ j, d j ≤ c) :
    Matrix.diagonal d ≤ c • (1 : Matrix (Fin J) (Fin J) ℝ) := by
  rw [Matrix.le_iff]
  convert Matrix.PosSemidef.diagonal (fun j ↦ sub_nonneg.mpr (hc j))
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma smul_one_le_diagonal {d : Fin J → ℝ} {c : ℝ} (hc : ∀ j, c ≤ d j) :
    c • (1 : Matrix (Fin J) (Fin J) ℝ) ≤ Matrix.diagonal d := by
  rw [Matrix.le_iff]
  convert Matrix.PosSemidef.diagonal (fun j ↦ sub_nonneg.mpr (hc j))
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma eigMin_smul_one (hJ : 0 < J) (c : ℝ) :
    eigMin (c • (1 : Matrix (Fin J) (Fin J) ℝ)) = c := by
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMin hJ (c • (1 : Matrix (Fin J) (Fin J) ℝ))
  simp [← hveq, Matrix.toEuclideanLin, inner_smul_right, hv1]

private lemma eigMax_smul_one (hJ : 0 < J) (c : ℝ) :
    eigMax (c • (1 : Matrix (Fin J) (Fin J) ℝ)) = c := by
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ (c • (1 : Matrix (Fin J) (Fin J) ℝ))
  simp [← hveq, Matrix.toEuclideanLin, inner_smul_right, hv1]

private lemma gradhEps_norm_sq_le_four {X : Type*} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (x : X)
    (v : EuclideanSpace ℝ (Fin J)) : ‖gradhEps c ε ν x v‖ ^ 2 ≤ 4 := by
  have hprob : ∀ p : EuclideanSpace ℝ (Fin J), (∀ j, 0 ≤ p.ofLp j) →
      (∑ j, p.ofLp j = 1) → ‖p‖ ≤ 1 := fun p hp0 hp1 ↦ by
    have hsq : ‖p‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin J, ‖p.ofLp j‖ ^ 2 = ∑ j : Fin J, p.ofLp j ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ j : Fin J, p.ofLp j := Finset.sum_le_sum fun j _ ↦ by
            have := hp1 ▸ Finset.single_le_sum (fun k _ ↦ hp0 k) (Finset.mem_univ j)
            nlinarith [hp0 j]
        _ = 1 := hp1
    nlinarith [norm_nonneg p]
  have hg : ‖gradhEps c ε ν x v‖ ≤ 2 := by
    rw [gradhEps_def]
    exact (norm_sub_le _ _).trans (add_le_add
      (hprob _ (fun j ↦ (gibbsWeight_pos c ε hJ hν x v j).le)
        (gibbsWeight_sum_eq_one c ε hJ hν x v))
      (hprob _ (fun j ↦ (hν j).le) hν_sum) |>.trans_eq (by norm_num))
  nlinarith [norm_nonneg (gradhEps c ε ν x v)]

private lemma eigMax_sum_gradhEps_le {X Ω : Type*} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α γ β : ℝ) (n : ℕ) (ω : Ω) :
    eigMax (∑ k ∈ Finset.Icc 1 n,
      Matrix.vecMulVec (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp) ≤
      4 * (n : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, Nat.cast_zero,
      mul_zero]
    rw [← zero_smul ℝ (1 : Matrix (Fin J) (Fin J) ℝ), eigMax_smul_one hJ]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    set u := gradhEps c ε ν (Xseq (n + 1) ω) (sgnV c ε ν Xseq V₀ α γ β n ω)
    have hvec : eigMax (Matrix.vecMulVec u.ofLp u.ofLp) ≤ ‖u‖ ^ 2 := by
      refine eigMax_le_of_forall hJ _ fun v ↦ ?_
      have hq : ⟪v, (Matrix.vecMulVec u.ofLp u.ofLp).toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        have hs : ∀ i : Fin J,
            (∑ j : Fin J, u.ofLp i * u.ofLp j * v.ofLp j) * v.ofLp i =
              (u.ofLp i * v.ofLp i) * ∑ j : Fin J, u.ofLp j * v.ofLp j := fun i ↦ by
          calc (∑ j : Fin J, u.ofLp i * u.ofLp j * v.ofLp j) * v.ofLp i
              = (u.ofLp i * ∑ j : Fin J, u.ofLp j * v.ofLp j) * v.ofLp i := by
                  congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]
            _ = (u.ofLp i * v.ofLp i) * ∑ j : Fin J, u.ofLp j * v.ofLp j := by ring
        simp_rw [hs, ← Finset.sum_mul, mul_comm (u.ofLp _) (v.ofLp _), sq]
      rw [hq, ← mul_pow]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
        exact abs_real_inner_le_norm u v)
    have h4 := gradhEps_norm_sq_le_four hJ c ε hν hν_sum (Xseq (n + 1) ω)
      (sgnV c ε ν Xseq V₀ α γ β n ω)
    have hadd := eigMax_add_le hJ
      (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp)
      (Matrix.vecMulVec u.ofLp u.ofLp)
    push_cast; linarith

private lemma sgnS_eigMax_pos {X Ω : Type*} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    (ν : Fin J → ℝ) (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ) (n : ℕ) (ω : Ω) :
    0 < eigMax (sgnS c ε ν Xseq V₀ α γ β n ω) := by
  obtain ⟨v, hv1, hveq⟩ := exists_unit_eq_eigMax hJ (sgnS c ε ν Xseq V₀ α γ β n ω)
  have hpd := @sgnS_posDef X Ω J c ε ν Xseq V₀ α γ hγ β n ω
  have hv0 : v.ofLp ≠ 0 := fun h ↦ by
    have : v = 0 := by ext i; exact congrFun h i
    simp [this] at hv1
  have hdot := hpd.re_dotProduct_pos hv0
  have hq : RCLike.re (star v.ofLp ⬝ᵥ (sgnS c ε ν Xseq V₀ α γ β n ω).mulVec v.ofLp) =
      ⟪v, (sgnS c ε ν Xseq V₀ α γ β n ω).toEuclideanLin v⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  linarith [hveq, hdot, hq]

/-- Lower bound on `eigMin (sgnRegMatrix J ν γ β (p * J))` via integral comparison. -/
theorem eigMin_sgnRegMatrix_mul_J_ge (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (p : ℕ) :
    γ * Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν *
        ((((p + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) ≤
      eigMin (sgnRegMatrix J ν γ β (p * J)) := by
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hstep : ∀ j : Fin J,
      γ * mν * ((((p + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) ≤
        γ * ν j * if (j : ℕ) < J - 1
          then ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β)
          else ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) := fun j ↦ by
    have hsum2 := le_sum_Icc_succ_rpow_neg hβ0 hβ1 p
    have hsum1 : ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
        ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β) := Finset.sum_le_sum fun m hm ↦
      rpow_neg_antitoneOn hβ0 (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.le_succ m)
    have hif : (((p + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β) ≤
        if (j : ℕ) < J - 1
          then ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β)
          else ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) := by
      split_ifs; exacts [hsum2.trans hsum1, hsum2]
    have hnn : 0 ≤ ((((p + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) :=
      div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by omega : 2 ≤ p + 2)) (sub_nonneg.mpr hβ1.le))) (sub_nonneg.mpr hβ1.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Finset.inf'_le ν (Finset.mem_univ j)) hγ)
      hif hnn (mul_nonneg hγ (hν j))
  rw [sgnRegMatrix_mul_J hJ hν γ β p]
  simpa [eigMin_smul_one hJ] using eigMin_mono hJ (smul_one_le_diagonal hstep)

/-- Lower bound on `eigMin (sgnRegMatrix J ν γ β n)` for arbitrary `n`. -/
theorem eigMin_sgnRegMatrix_ge (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    γ * Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν *
        ((((n / J + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) ≤
      eigMin (sgnRegMatrix J ν γ β n) :=
  (eigMin_sgnRegMatrix_mul_J_ge hJ hν hγ hβ0 hβ1 (n / J)).trans
    (eigMin_mono hJ (sgnRegMatrix_mono ν hγ β (Nat.div_mul_le_self n J)))

/-- Upper bound `eigMax (sgnRegMatrix J ν γ β n) ≤ γ * max(ν) * (n / J + 1)^(1 - β) / (1 - β)`. -/
theorem eigMax_sgnRegMatrix_le (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    eigMax (sgnRegMatrix J ν γ β n) ≤
      γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν *
        (((n / J + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β)) := by
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmono : sgnRegMatrix J ν γ β n ≤ sgnRegMatrix J ν γ β ((n / J + 1) * J) :=
    sgnRegMatrix_mono ν hγ β (by
      have := Nat.div_add_mod n J; have := Nat.mod_lt n hJ; rw [add_mul, one_mul]; nlinarith)
  have hdiag : sgnRegMatrix J ν γ β ((n / J + 1) * J) ≤
      (γ * Mν * (((n / J + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β))) •
        (1 : Matrix (Fin J) (Fin J) ℝ) := by
    rw [sgnRegMatrix_mul_J hJ hν γ β (n / J + 1)]
    refine diagonal_le_smul_one fun j ↦ ?_
    have hsum1 := sum_Icc_rpow_neg_le hβ0 hβ1 (n / J + 1)
    have hsum2 : ∑ m ∈ Finset.Icc 1 (n / J + 1), ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
        ∑ m ∈ Finset.Icc 1 (n / J + 1), (m : ℝ) ^ (-β) := Finset.sum_le_sum fun m hm ↦
      rpow_neg_antitoneOn hβ0 (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.le_succ m)
    have hif : (if (j : ℕ) < J - 1
          then ∑ m ∈ Finset.Icc 1 (n / J + 1), (m : ℝ) ^ (-β)
          else ∑ m ∈ Finset.Icc 1 (n / J + 1), ((m + 1 : ℕ) : ℝ) ^ (-β)) ≤
        ((n / J + 1 : ℕ) : ℝ) ^ (1 - β) / (1 - β) := by
      split_ifs; exacts [hsum1, hsum2.trans hsum1]
    have hif_nn : 0 ≤ if (j : ℕ) < J - 1
          then ∑ m ∈ Finset.Icc 1 (n / J + 1), (m : ℝ) ^ (-β)
          else ∑ m ∈ Finset.Icc 1 (n / J + 1), ((m + 1 : ℕ) : ℝ) ^ (-β) := by
      split_ifs <;> exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hνj := Finset.le_sup' ν (Finset.mem_univ j)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hνj hγ) hif hif_nn
      (mul_nonneg hγ (le_trans (hν j) hνj))
  simpa [eigMax_smul_one hJ] using eigMax_mono hJ (hmono.trans hdiag)

/-- For `1 ≤ n`, `eigMax (sgnRegMatrix J ν γ β n) ≤ γ * max(ν) * n^(1 - β) / (1 - β)`. -/
theorem eigMax_sgnRegMatrix_le_rpow (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    eigMax (sgnRegMatrix J ν γ β n) ≤
      γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν * ((n : ℝ) ^ (1 - β) / (1 - β)) := by
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  by_cases hJ2 : 2 ≤ J
  · have hle : n / J + 1 ≤ n := by
      have hmul : 2 * (n / J) ≤ J * (n / J) := Nat.mul_le_mul_right _ hJ2
      have hle_n : J * (n / J) ≤ n := Nat.mul_div_le n J
      omega
    have hle_r : ((n / J + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    have hpow := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (sub_nonneg.mpr hβ1.le))
      (sub_nonneg.mpr hβ1.le)
    exact (eigMax_sgnRegMatrix_le hJ hν hγ hβ0 hβ1 n).trans
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hγ hMν))
  · have hJ1 : J = 1 := by omega
    subst hJ1
    have hle : sgnRegMatrix 1 ν γ β (n * 1) ≤
        (γ * Mν * ((n : ℝ) ^ (1 - β) / (1 - β))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [sgnRegMatrix_mul_J hJ hν γ β n]
      refine diagonal_le_smul_one fun j ↦ ?_
      simp only [show ¬ (j : ℕ) < 1 - 1 by omega, ↓reduceIte]
      have hsum2 : ∑ m ∈ Finset.Icc 1 n, ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
          ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ (-β) := Finset.sum_le_sum fun m hm ↦
        rpow_neg_antitoneOn hβ0 (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)
          (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.le_succ m)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Finset.le_sup' ν (Finset.mem_univ j)) hγ)
        (hsum2.trans (sum_Icc_rpow_neg_le hβ0 hβ1 n))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _) (mul_nonneg hγ hMν)
    simpa [mul_one, eigMax_smul_one hJ] using eigMax_mono hJ hle

/-- Lower bound on `eigMin (sgnS ... n ω)` via `1 + sgnRegMatrix`. -/
theorem eigMin_sgnS_ge {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (n : ℕ) (ω : Ω) :
    1 + γ * Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν *
        ((((n / J + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) ≤
      eigMin (sgnS c ε ν Xseq V₀ α γ β n ω) := by
  have hge : 1 + sgnRegMatrix J ν γ β n ≤ sgnS c ε ν Xseq V₀ α γ β n ω := by
    rw [Matrix.le_iff, sgnS_eq_one_add_sum]
    have hsum_psd : (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
        (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp).PosSemidef := by
      induction n with
      | zero => simp [Matrix.PosSemidef.zero]
      | succ n ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
        exact ih.add (Matrix.posSemidef_vecMulVec_self_star _)
    simpa [add_sub_cancel_left] using hsum_psd
  have h1 := (eigMin_add_ge hJ 1 (sgnRegMatrix J ν γ β n)).trans (eigMin_mono hJ hge)
  rw [show eigMin (1 : Matrix (Fin J) (Fin J) ℝ) = 1 by simpa using eigMin_smul_one hJ 1] at h1
  linarith [eigMin_sgnRegMatrix_ge hJ hν hγ hβ0 hβ1 n]

/-- Sharp upper bound on `eigMax (sgnS ... n ω)⁻¹` (`\eqref{eq:boundlambda_SnSGN_max}` step 1). -/
theorem eigMax_sgnS_inv_le_sharp {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hJn : J ≤ n) (ω : Ω) :
    let mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤
      (1 - β) / (1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β))) := by
  dsimp only
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmν_nn : 0 ≤ mν := Finset.le_inf' _ _ fun j _ ↦ hν j
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hdiv : (n : ℝ) / J + 1 ≤ ((n / J + 2 : ℕ) : ℝ) := by
    have hq : n < (n / J + 1) * J := by
      have := Nat.div_add_mod n J; have := Nat.mod_lt n hJ; rw [add_mul, one_mul]; nlinarith
    have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
    have : (n : ℝ) / J < (n / J : ℕ) + 1 := (div_lt_iff₀ hJpos).mpr (by exact_mod_cast hq)
    push_cast; linarith
  have hge1 : 1 ≤ (n : ℝ) / J := (one_le_div (Nat.cast_pos.mpr hJ)).mpr (by exact_mod_cast hJn)
  have hpow := Real.rpow_le_rpow (by linarith) hdiv h1mβ.le
  have hdiff_nn : 0 ≤ ((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by norm_num) (by linarith) h1mβ.le)
  have hlhs_pos :
      0 < 1 + γ * mν * ((((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) := by
    have := mul_nonneg (mul_nonneg hγ hmν_nn) (div_nonneg hdiff_nn h1mβ.le); linarith
  have heig : 1 + γ * mν * ((((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) ≤
      eigMin (sgnS c ε ν Xseq V₀ α γ β n ω) := by
    have hsub : (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β) ≤
        (((n / J + 2 : ℕ) : ℝ) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hpow _) h1mβ.le
    have h1 := add_le_add_right (mul_le_mul_of_nonneg_left hsub (mul_nonneg hγ hmν_nn)) 1
    linarith [h1, eigMin_sgnS_ge hJ c ε hν Xseq V₀ α hγ hβ0 hβ1 n ω]
  rw [eigMin_pos_inv_eigMax hJ (sgnS_posDef c ε Xseq V₀ α hγ β n ω)]
  refine (inv_anti₀ hlhs_pos heig).trans_eq ?_
  have hden : 1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) ≠ 0 := by
    have := mul_nonneg (mul_nonneg hγ hmν_nn) hdiff_nn; linarith
  field_simp [h1mβ.ne', hden]

/-- **Upper bound on `eigMax (sgnS ... n ω)⁻¹` (`\eqref{eq:boundlambda_SnSGN_max}`)** assuming
positive denominator `1 - 2 * γ * min(ν) + γ * min(ν) * (n / J - 1)^(1 - β) > 0`. -/
theorem eigMax_sgnS_inv_le {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n : ℕ} (hJn : J ≤ n) (ω : Ω)
    (hdenom : 0 < 1 - 2 * γ * Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν +
      γ * Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν * ((n : ℝ) / J - 1) ^ (1 - β)) :
    let mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤
      (1 - 2 * γ * mν + γ * mν * ((n : ℝ) / J - 1) ^ (1 - β))⁻¹ := by
  dsimp only
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmν_nn : 0 ≤ mν := Finset.le_inf' _ _ fun j _ ↦ hν j
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hge1 : 1 ≤ (n : ℝ) / J := (one_le_div (Nat.cast_pos.mpr hJ)).mpr (by exact_mod_cast hJn)
  have hpow1 := Real.rpow_le_rpow (by linarith : 0 ≤ (n : ℝ) / J - 1) (by linarith) h1mβ.le
  have h2le : (2 : ℝ) ^ (1 - β) ≤ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - β ≤ 1)
    simpa using this
  have hdiff_nn : 0 ≤ ((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β) :=
    sub_nonneg.mpr (Real.rpow_le_rpow (by norm_num) (by linarith) h1mβ.le)
  have hfrac_ge := le_div_self hdiff_nn h1mβ (by linarith)
  have hbound : 1 - 2 * γ * mν + γ * mν * ((n : ℝ) / J - 1) ^ (1 - β) ≤
      1 + γ * mν * ((((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)) := by
    have hpow2 : ((n : ℝ) / J - 1) ^ (1 - β) ≤ ((n : ℝ) / J + 1) ^ (1 - β) :=
      Real.rpow_le_rpow (by linarith) (by linarith) h1mβ.le
    have h1 : ((n : ℝ) / J - 1) ^ (1 - β) - 2 ≤
        ((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β) := by linarith
    linarith [mul_le_mul_of_nonneg_left (h1.trans hfrac_ge) (mul_nonneg hγ hmν_nn)]
  have hsharp : eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤
      (1 - β) / (1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β))) :=
    eigMax_sgnS_inv_le_sharp hJ c ε hν Xseq V₀ α hγ hβ0 hβ1 hJn ω
  have hden : 1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) ≠ 0 := by
    have := mul_nonneg (mul_nonneg hγ hmν_nn) hdiff_nn; linarith
  have hinv_eq :
      (1 - β) / (1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β))) =
        (1 + γ * mν * ((((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) / (1 - β)))⁻¹ := by
    field_simp [h1mβ.ne', hden]
  exact (hsharp.trans_eq hinv_eq).trans (inv_anti₀ hdenom hbound)

/-- Upper bound on `eigMax (sgnS ... n ω)`. -/
theorem eigMax_sgnS_le {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (n : ℕ) (ω : Ω) :
    eigMax (sgnS c ε ν Xseq V₀ α γ β n ω) ≤
      1 + 4 * (n : ℝ) + γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν *
        (((n : ℝ) / J + 1) ^ (1 - β) / (1 - β)) := by
  have h1id : eigMax (1 : Matrix (Fin J) (Fin J) ℝ) = 1 := by simpa using eigMax_smul_one hJ 1
  have hS : eigMax (sgnS c ε ν Xseq V₀ α γ β n ω) ≤
      1 + 4 * (n : ℝ) + eigMax (sgnRegMatrix J ν γ β n) := by
    rw [sgnS_eq_one_add_sum]
    have h12 := eigMax_add_le hJ (1 + ∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp)
      (sgnRegMatrix J ν γ β n)
    have h1 := eigMax_add_le hJ 1 (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp)
    have hsum := eigMax_sum_gradhEps_le hJ c ε hν hν_sum Xseq V₀ α γ β n ω
    linarith [h1id, h1, h12, hsum]
  have hdiv_le : ((n / J : ℕ) : ℝ) ≤ (n : ℝ) / J :=
    (le_div_iff₀ (Nat.cast_pos.mpr hJ)).mpr (by exact_mod_cast Nat.div_mul_le_self n J)
  have hdiv : ((n / J + 1 : ℕ) : ℝ) ≤ (n : ℝ) / J + 1 := by push_cast; linarith
  have hpow := div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hdiv (sub_nonneg.mpr hβ1.le)) (sub_nonneg.mpr hβ1.le)
  have hMν : 0 ≤ Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν :=
    (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  linarith [eigMax_sgnRegMatrix_le hJ (fun j ↦ (hν j).le) hγ hβ0 hβ1 n,
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hγ hMν)]

/-- **Repaired sharp lower bound on `eigMin (sgnS ... n ω)⁻¹` (`\eqref{eq:boundlambda_SnSGN_min}`)**
with `(n / J + 1)^(1 - β)`. -/
theorem eigMin_sgnS_inv_ge_sharp {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (n : ℕ) (ω : Ω) :
    let Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    (1 - β) / (1 - β + 4 * (1 - β) * (n : ℝ) + γ * Mν * ((n : ℝ) / J + 1) ^ (1 - β)) ≤
      eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
  dsimp only
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  rw [eigMin_pos_inv_eigMax' hJ (sgnS_posDef c ε Xseq V₀ α hγ β n ω)]
  have hinv := inv_anti₀ (sgnS_eigMax_pos hJ c ε ν Xseq V₀ α hγ β n ω)
    (eigMax_sgnS_le hJ c ε hν hν_sum Xseq V₀ α hγ hβ0 hβ1 n ω)
  have hden : 1 - β + 4 * (1 - β) * (n : ℝ) + γ * Mν * ((n : ℝ) / J + 1) ^ (1 - β) ≠ 0 := by
    have hnn1 : 0 ≤ γ * Mν * ((n : ℝ) / J + 1) ^ (1 - β) :=
      mul_nonneg (mul_nonneg hγ hMν) (Real.rpow_nonneg (by positivity) _)
    have hnn2 : 0 ≤ 4 * (1 - β) * (n : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) h1mβ.le) (Nat.cast_nonneg n)
    linarith
  refine hinv.trans_eq' ?_
  have hdiv :
      (1 - β) / (1 - β + 4 * (1 - β) * (n : ℝ) + γ * Mν * ((n : ℝ) / J + 1) ^ (1 - β)) =
        (1 + 4 * (n : ℝ) + γ * Mν * (((n : ℝ) / J + 1) ^ (1 - β) / (1 - β)))⁻¹ := by
    field_simp [h1mβ.ne', hden]
  simpa [Mν] using hdiv.symm

/-- **Linear lower bound on `eigMin (sgnS ... n ω)⁻¹` (`\eqref{eq:boundlambda_SnSGN_min}` RHS)**:
`(1 + (4 + 2 * γ * max(ν)) * n)⁻¹ ≤ eigMin (sgnS ... n ω)⁻¹` for all `n`. -/
theorem eigMin_sgnS_inv_ge {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ) (ε : ℝ)
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hβ0 : 0 ≤ β) (n : ℕ) (ω : Ω) :
    let Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
    (1 + (4 + 2 * γ * Mν) * (n : ℝ))⁻¹ ≤ eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ := by
  dsimp only
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  have hreg_le : eigMax (sgnRegMatrix J ν γ β n) ≤ 2 * γ * Mν * (n : ℝ) := by
    rw [sgnRegMatrix_eq_diagonal hJ (fun j ↦ (hν j).le) γ β n]
    have hdiag : Matrix.diagonal (fun j : Fin J ↦ γ * ν j * ∑ k ∈ (Finset.Icc 1 n).filter
        (fun k ↦ sgnEll J k hJ = j), (1 + ((k / J : ℕ) : ℝ)) ^ (-β)) ≤
        (2 * γ * Mν * (n : ℝ)) • (1 : Matrix (Fin J) (Fin J) ℝ) := by
      refine diagonal_le_smul_one fun j ↦ ?_
      have hterm : ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
          (1 + ((k / J : ℕ) : ℝ)) ^ (-β) ≤ (n : ℝ) := by
        calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
              (1 + ((k / J : ℕ) : ℝ)) ^ (-β)
            ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [Real.rpow_neg (by positivity)]
                exact inv_le_one_of_one_le₀
                  (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (k / J)]) hβ0)
          _ ≤ (n : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
      have hsum_nn :
          0 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
            (1 + ((k / J : ℕ) : ℝ)) ^ (-β) :=
        Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg
          (add_nonneg zero_le_one (Nat.cast_nonneg (k / J))) (-β)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (Finset.le_sup' ν (Finset.mem_univ j)) hγ)
        hterm hsum_nn (mul_nonneg hγ hMν)
      linarith [mul_nonneg (mul_nonneg hγ hMν) (Nat.cast_nonneg (α := ℝ) n)]
    simpa [eigMax_smul_one hJ] using eigMax_mono hJ hdiag
  have hmax : eigMax (sgnS c ε ν Xseq V₀ α γ β n ω) ≤ 1 + (4 + 2 * γ * Mν) * (n : ℝ) := by
    rw [sgnS_eq_one_add_sum]
    have h12 := eigMax_add_le hJ (1 + ∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp)
      (sgnRegMatrix J ν γ β n)
    have h1 := eigMax_add_le hJ 1 (∑ k ∈ Finset.Icc 1 n, Matrix.vecMulVec
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp
      (gradhEps c ε ν (Xseq k ω) (sgnV c ε ν Xseq V₀ α γ β (k - 1) ω)).ofLp)
    have h1id : eigMax (1 : Matrix (Fin J) (Fin J) ℝ) = 1 := by simpa using eigMax_smul_one hJ 1
    have hsum := eigMax_sum_gradhEps_le hJ c ε hν hν_sum Xseq V₀ α γ β n ω
    linarith [h1id, h1, h12, hsum, hreg_le]
  rw [eigMin_pos_inv_eigMax' hJ (sgnS_posDef c ε Xseq V₀ α hγ β n ω)]
  exact inv_anti₀ (sgnS_eigMax_pos hJ c ε ν Xseq V₀ α hγ β n ω) hmax

private lemma sgnRegMatrix_diag_entry_le (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin J) :
    γ * ν j * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) ≤
      γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν * ((n : ℝ) ^ (1 - β) / (1 - β)) := by
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  let p : ℕ := if 2 ≤ J then n / J + 1 else n
  have hn_le_pJ : n ≤ p * J := by
    dsimp only [p]; split_ifs with hJ2
    · have := Nat.div_add_mod n J; have := Nat.mod_lt n hJ; rw [add_mul, one_mul]; nlinarith
    · have hJ1 : J = 1 := by omega
      simp [hJ1]
  have hp_le_n : p ≤ n := by
    dsimp only [p]; split_ifs with hJ2
    · have hmul : 2 * (n / J) ≤ J * (n / J) := Nat.mul_le_mul_right _ hJ2
      have hle_n : J * (n / J) ≤ n := Nat.mul_div_le n J
      omega
    · rfl
  have hsub : ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) ≤
      ∑ k ∈ (Finset.Icc 1 (p * J)).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hn_le_pJ))
      fun k _ _ ↦ Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg (k / J))) (-β)
  have hsum_p : ∑ k ∈ (Finset.Icc 1 (p * J)).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) ≤ (p : ℝ) ^ (1 - β) / (1 - β) := by
    rw [sum_filter_sgnEll_mul_J hJ β p j]
    have hsum1 := sum_Icc_rpow_neg_le hβ0 hβ1 p
    have hsum2 : ∑ m ∈ Finset.Icc 1 p, ((m + 1 : ℕ) : ℝ) ^ (-β) ≤
        ∑ m ∈ Finset.Icc 1 p, (m : ℝ) ^ (-β) := Finset.sum_le_sum fun m hm ↦
      rpow_neg_antitoneOn hβ0 (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1)
        (Nat.cast_pos.mpr (Nat.succ_pos m)) (by exact_mod_cast Nat.le_succ m)
    split_ifs; exacts [hsum1, hsum2.trans hsum1]
  have hsum_n : ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
      (1 + ((k / J : ℕ) : ℝ)) ^ (-β) ≤ (n : ℝ) ^ (1 - β) / (1 - β) :=
    hsub.trans (hsum_p.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp_le_n) (sub_nonneg.mpr hβ1.le))
      (sub_nonneg.mpr hβ1.le)))
  have hsum_nn : 0 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
      (1 + ((k / J : ℕ) : ℝ)) ^ (-β) :=
    Finset.sum_nonneg fun k _ ↦
      Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg (k / J))) (-β)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Finset.le_sup' ν (Finset.mem_univ j)) hγ)
    hsum_n hsum_nn (mul_nonneg hγ hMν)

/-! ### 4. Sublinear Decay Bound (`\eqref{eq:ratemajRn}`) -/

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- **Sublinear decay bound `\eqref{eq:ratemajRn}` in `ℓ²` operator norm**:
`‖n⁻¹ • R_n‖ ≤ (γ * max(ν) / (1 - β)) / n^β` for all `n ≥ 1`. -/
theorem norm_inv_smul_sgnRegMatrix_le (hJ : 0 < J) {ν : Fin J → ℝ} (hν : ∀ j, 0 ≤ ν j)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ ≤
      (γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν / (1 - β)) / (n : ℝ) ^ β := by
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hnorm_diag : ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ ≤
      (n : ℝ)⁻¹ * (γ * Mν * ((n : ℝ) ^ (1 - β) / (1 - β))) := by
    rw [sgnRegMatrix_eq_diagonal hJ hν γ β n, ← Matrix.diagonal_smul, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le)
        (mul_nonneg (mul_nonneg hγ hMν) (div_nonneg (Real.rpow_nonneg hn_pos.le _) h1mβ.le)))]
    intro j
    have hd_nn : 0 ≤ γ * ν j * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
        (1 + ((k / J : ℕ) : ℝ)) ^ (-β) := mul_nonneg (mul_nonneg hγ (hν j))
      (Finset.sum_nonneg fun k _ ↦
        Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg (k / J))) (-β))
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hd_nn)]
    exact mul_le_mul_of_nonneg_left (sgnRegMatrix_diag_entry_le hJ hν hγ hβ0 hβ1 hn j)
      (inv_nonneg.mpr hn_pos.le)
  refine hnorm_diag.trans_eq ?_
  rw [Real.rpow_sub hn_pos, Real.rpow_one]; field_simp [hn_pos.ne', h1mβ.ne']

end L2Norm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

/-- **Sublinear decay bound `\eqref{eq:ratemajRn}` in Frobenius norm**:
`‖n⁻¹ • R_n‖_F ≤ (√J * γ * max(ν) / (1 - β)) / n^β` for all `n ≥ 1`. -/
theorem frobenius_norm_inv_smul_sgnRegMatrix_le (hJ : 0 < J) {ν : Fin J → ℝ}
    (hν : ∀ j, 0 ≤ ν j) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℝ)⁻¹ • sgnRegMatrix J ν γ β n‖ ≤
      (Real.sqrt J * γ * Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν / (1 - β)) /
        (n : ℝ) ^ β := by
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν : 0 ≤ Mν := (hν ⟨0, hJ⟩).trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let d : Fin J → ℝ := fun j ↦ γ * ν j * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ sgnEll J k hJ = j),
    (1 + ((k / J : ℕ) : ℝ)) ^ (-β)
  let B : ℝ := (n : ℝ)⁻¹ * (γ * Mν * ((n : ℝ) ^ (1 - β) / (1 - β)))
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (mul_nonneg (mul_nonneg hγ hMν) (div_nonneg (Real.rpow_nonneg hn_pos.le _) h1mβ.le))
  rw [sgnRegMatrix_eq_diagonal hJ hν γ β n, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  change Real.sqrt (∑ i : Fin J, ∑ j : Fin J, ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ)) ≤
    (Real.sqrt J * γ * Mν / (1 - β)) / (n : ℝ) ^ β
  have hsum_sq : ∑ i : Fin J, ∑ j : Fin J,
      ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ) ≤ (J : ℝ) * B ^ 2 := by
    have hrow : ∀ i : Fin J, ∑ j : Fin J,
        ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ) ≤ B ^ 2 := fun i ↦ by
      have hd_nn : 0 ≤ d i := mul_nonneg (mul_nonneg hγ (hν i))
        (Finset.sum_nonneg fun k _ ↦
          Real.rpow_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg (k / J))) (-β))
      have hite : ∀ j : Fin J, ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ) =
          if i = j then ((n : ℝ)⁻¹ * d i) ^ 2 else 0 := fun j ↦ by
        simp only [Real.rpow_two, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp only [ite_true, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hn_pos.le), abs_of_nonneg hd_nn]
        · simp [hij]
      simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hn_pos.le) hd_nn)
        (mul_le_mul_of_nonneg_left (sgnRegMatrix_diag_entry_le hJ hν hγ hβ0 hβ1 hn i)
          (inv_nonneg.mpr hn_pos.le)) 2
    calc ∑ i : Fin J, ∑ j : Fin J, ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ)
        ≤ ∑ _ : Fin J, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (J : ℝ) * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc Real.sqrt (∑ i : Fin J, ∑ j : Fin J, ‖((n : ℝ)⁻¹ • Matrix.diagonal d) i j‖ ^ (2 : ℝ))
      ≤ Real.sqrt ((J : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = Real.sqrt J * B := by rw [Real.sqrt_mul (Nat.cast_nonneg J), Real.sqrt_sq hB_nn]
    _ = (Real.sqrt J * γ * Mν / (1 - β)) / (n : ℝ) ^ β := by
        dsimp only [B]
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
        field_simp [hn_pos.ne', h1mβ.ne', (Real.rpow_pos_of_pos hn_pos β).ne']

end FrobeniusNorm

end RegularizationDecompositionAndBounds

end Papers.arxiv_2107_05291
