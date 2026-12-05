module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2107_07833.Defs

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2107_07833.ConstantOrDictator
import Papers.arxiv_2107_07833.CubeReduction
import Papers.arxiv_2107_07833.L2Sparse
import Papers.arxiv_2107_07833.SumOfCosets

/-!
# Main $L_2$ Structure Theorems for Nearly Linear Functions on $S_n$

Formalization of Section 2.7 and the corresponding Section 1 main $L_2$ structure and dictator
approximation theorems on `Equiv.Perm (Fin n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.thm_main_2_direct`, `Papers.arxiv_2107_07833.thm_main_2_converse`:
  direct and converse $L_2$ characterization of linear functions on $S_n$ close to Boolean in $L_2$
  via $\varepsilon$-disjoint coset sums.
- `Papers.arxiv_2107_07833.thm_main_2a_literal_false`, `Papers.arxiv_2107_07833.thm_main_2a`:
  disproof of the literal Hamming conclusion $\Pr[f \neq g] = O(\varepsilon / \delta)$ for real
  linear functions close to Boolean in $L_2$, together with the sharp $L_2$ dictator approximation
  $\mathbb{E}[(f - g)^2] = O(\varepsilon / \delta)$ established by the paper's proof.
- `Papers.arxiv_2107_07833.thm_main_1_direct`, `Papers.arxiv_2107_07833.thm_main_1_converse`:
  direct and converse characterization of Boolean functions on $S_n$ close to linear in $L_2$ via
  $\varepsilon$-disjoint coset unions.
- `Papers.arxiv_2107_07833.thm_main_1a`: dictator approximation for Boolean functions on $S_n$
  close to linear in $L_2$ and bounded away from constants.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`, lines 130–170, 698–755):
  - `\label{thm:main-2}` (direct and converse): `thm_main_2_direct`, `thm_main_2_converse`.
  - `\label{thm:main-2a}` (literal statement disproof and $L_2$ repair):
    `thm_main_2a_literal_false`, `thm_main_2a`.
  - `\label{thm:main-1}` (direct and converse): `thm_main_1_direct`, `thm_main_1_converse`.
  - `\label{thm:main-1a}`: `thm_main_1a`.

## Formalization Notes

- In `filmus2021.tex:167-170` (`\label{thm:main-2a}`, `arXiv:2107.07833`), the stated conclusion
  reads $\Pr[f \neq g] = O(\varepsilon / \delta)$ for a real-valued linear function $f$ that is
  $\varepsilon$-close to Boolean in $L_2$. This literal Hamming-distance conclusion is false for
  every $n \ge 2$ (`thm_main_2a_literal_false`), because a small uniform perturbation
  $f = (1 - 2\eta) x_{0, 0} + \eta$ satisfies $f(\pi) \notin \{0, 1\}$ everywhere while every
  dictator $g$ is $\{0, 1\}$-valued, giving $\Pr[f \neq g] = 1$. The proof in
  `filmus2021.tex:729-737` and the downstream application at `filmus2021.tex:754` establish and use
  the sharp $L_2$ bound $\mathbb{E}[(f - g)^2] = O(\varepsilon / \delta)$, formalized in
  `thm_main_2a`.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Private $L_2$, Expectation, and Structural Helpers -/

section Helpers

private lemma symExpect_sub_sq_le_two_mul {n : ℕ} (a b c : Equiv.Perm (Fin n) → ℝ) :
    symExpect (fun π ↦ (a π - c π) ^ 2) ≤
      2 * symExpect (fun π ↦ (a π - b π) ^ 2) + 2 * symExpect (fun π ↦ (b π - c π) ^ 2) := by
  have hpt : ∀ π : Equiv.Perm (Fin n),
      (a π - c π) ^ 2 ≤ 2 * (a π - b π) ^ 2 + 2 * (b π - c π) ^ 2 := fun π ↦ by
    nlinarith [sq_nonneg ((a π - b π) - (b π - c π))]
  calc
    symExpect (fun π ↦ (a π - c π) ^ 2)
        ≤ symExpect (fun π ↦ 2 * (a π - b π) ^ 2 + 2 * (b π - c π) ^ 2) := symExpect_mono hpt
    _ = 2 * symExpect (fun π ↦ (a π - b π) ^ 2) + 2 * symExpect (fun π ↦ (b π - c π) ^ 2) := by
        rw [symExpect_add, symExpect_smul, symExpect_smul]

private lemma symExpect_one_sub {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    symExpect (fun π ↦ 1 - f π) = 1 - symExpect f := by
  rw [symExpect_sub, symExpect_const]

private lemma symExpect_sub_sqrt_le {n : ℕ} {a b : Equiv.Perm (Fin n) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL2 : symExpect (fun π ↦ (a π - b π) ^ 2) ≤ M) :
    symExpect a - Real.sqrt M ≤ symExpect b := by
  have hsq : (symExpect a - symExpect b) ^ 2 ≤ Real.sqrt M ^ 2 := by
    rw [Real.sq_sqrt hM]
    calc
      (symExpect a - symExpect b) ^ 2
          = symExpect (fun π ↦ a π - b π) ^ 2 := by rw [symExpect_sub]
      _ ≤ symExpect (fun π ↦ (a π - b π) ^ 2) := sq_symExpect_le_symExpect_sq _
      _ ≤ M := hL2
  have habs : |symExpect a - symExpect b| ≤ Real.sqrt M :=
    (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (Real.sqrt_nonneg M))
  linarith [(abs_le.mp habs).2]

private lemma symExpect_cosetSum_le_sq {n : ℕ} (𝒞 : Finset (Fin n × Fin n)) :
    symExpect (cosetSum 𝒞) ≤ symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) := by
  refine symExpect_mono fun π ↦ ?_
  rw [cosetSum_eq_natCast_card_filter]
  set m : ℕ := (𝒞.filter fun p ↦ π p.1 = p.2).card
  rcases m with _ | k
  · simp
  · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith

private lemma eq_zero_of_symExpect_nonneg_le_zero {n : ℕ} {h : Equiv.Perm (Fin n) → ℝ}
    (h0 : ∀ π, 0 ≤ h π) (hle : symExpect h ≤ 0) (π : Equiv.Perm (Fin n)) : h π = 0 := by
  have hcard_pos : (0 : ℝ) < (@Fintype.card (Equiv.Perm (Fin n)) instFintypePerm : ℝ) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ instFintypePerm _)
  rw [symExpect_apply, div_nonpos_iff] at hle
  have hsum_le : (@Finset.univ (Equiv.Perm (Fin n)) instFintypePerm).sum h ≤ 0 := by
    rcases hle with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  have hsum0 : (@Finset.univ (Equiv.Perm (Fin n)) instFintypePerm).sum h = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun σ _ ↦ h0 σ)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ h0 σ).mp hsum0 π
    (@Finset.mem_univ _ instFintypePerm π)

private lemma isBooleanValued_of_symProb_lt_inv_factorial {n : ℕ}
    {g : Equiv.Perm (Fin n) → ℝ}
    (hlt : symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) < 1 / (n.factorial : ℝ)) :
    IsBooleanValued g := by
  classical
  refine isBooleanValued_iff.mpr fun π ↦ ?_
  by_contra hnot
  push Not at hnot
  have hcard : @Fintype.card (Equiv.Perm (Fin n)) instFintypePerm = n.factorial := by
    convert Fintype.card_perm (α := Fin n)
    exact (Fintype.card_fin n).symm
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hge : 1 / (n.factorial : ℝ) ≤ symProb (fun σ ↦ g σ ≠ 0 ∧ g σ ≠ 1) := by
    rw [symProb_def, symExpect_apply, hcard]
    refine div_le_div_of_nonneg_right ?_ hfac_pos.le
    refine le_trans ?_ (Finset.single_le_sum
      (fun _ _ ↦ by split_ifs <;> norm_num) (@Finset.mem_univ _ instFintypePerm π))
    simp [hnot]
  linarith

private lemma isCloseToBooleanL2_of_boolean_L2 {n : ℕ} {f F : Equiv.Perm (Fin n) → ℝ} {ε : ℝ}
    (hf : IsBooleanValued f) (hL2 : symExpect (fun π ↦ (f π - F π) ^ 2) ≤ ε) :
    IsCloseToBooleanL2 ε F := by
  refine isCloseToBooleanL2_iff.mpr ((symExpect_mono fun π ↦ ?_).trans hL2)
  have hdist : distZeroOne (F π) ≤ |F π - f π| :=
    distZeroOne_le_abs_sub_of_mem (isBooleanValued_iff.mp hf π)
  have hsq : distZeroOne (F π) ^ 2 ≤ (F π - f π) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (distZeroOne_nonneg (F π)) hdist 2
  have hsym : (F π - f π) ^ 2 = (f π - F π) ^ 2 := by ring
  linarith

private lemma l2_approx_dictator_or_cosetSum :
    ∃ (ε₀ L M : ℝ), 0 < ε₀ ∧ 1 ≤ L ∧ 0 < M ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL2 ε f → ε ≤ ε₀ →
        (∃ H : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator H ∧ symExpect (fun π ↦ (f π - H π) ^ 2) ≤ M * ε) ∨
        (∃ (𝒞 : Finset (Fin n × Fin n)) (flip : Bool),
          IsEpsDisjointCosetFamily L ε 𝒞 ∧
          symExpect (fun π ↦ ((if flip then 1 - f π else f π) - cosetSum 𝒞 π) ^ 2) ≤ M * ε) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hsparse⟩ := lem_l2_sparse
  obtain ⟨N, ε₁, L₁, K₁, hε₁, hL₁, hK₁, hsum⟩ := lem_sum_of_cosets_direct C₁
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  let ε₀ : ℝ := min 1 (min (ε₁ / C₂) (1 / (2 * C₂ * (N.factorial : ℝ))))
  let L : ℝ := max 1 (max L₁ (L₁ * C₂))
  let M : ℝ := 2 * C₂ * (1 + K₁)
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    exact lt_min zero_lt_one (lt_min (div_pos hε₁ hC₂) (by positivity))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨ε₀, L, M, hε₀_pos, hL1, hM_pos, fun n _ f ε hLin hBool hε_le ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hBool.nonneg
  have hε_le1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hC₂ε_le : C₂ * ε ≤ ε₁ := by
    have h1 : ε ≤ ε₁ / C₂ := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ hC₂).mp h1 |> fun h ↦ by linarith
  obtain ⟨e, eMat, heVal, hEcard, hL2_fg, hL0_g⟩ := hsparse n f ε hLin hBool hε_le1
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
    (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
  by_cases hnN : N ≤ n
  · obtain ⟨𝒞, flip, h𝒞_raw, _, hL2_g𝒞⟩ :=
      hsum n hnN e eMat (C₂ * ε) hC₂ε_le heVal hEcard (isCloseToBooleanL0_iff.mpr hL0_g)
    obtain ⟨_, _, h𝒞_card, h𝒞_pairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞_raw
    have h𝒞 : IsEpsDisjointCosetFamily L ε 𝒞 := by
      refine isEpsDisjointCosetFamily_iff.mpr ⟨by linarith, hε_nn, ?_, ?_⟩
      · have hLL₁ : L₁ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
        exact h𝒞_card.trans (mul_le_mul_of_nonneg_right hLL₁ (Nat.cast_nonneg n))
      · have hLLC : L₁ * C₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
        have hstep : L₁ * (C₂ * ε) * (n : ℝ) ^ 2 = (L₁ * C₂) * ε * (n : ℝ) ^ 2 := by ring
        rw [hstep] at h𝒞_pairs
        exact h𝒞_pairs.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLLC hε_nn) (sq_nonneg _))
    refine Or.inr ⟨𝒞, flip, h𝒞, ?_⟩
    cases flip
    · simp only [Bool.false_eq_true, ↓reduceIte] at hL2_g𝒞 ⊢
      have htri := symExpect_sub_sq_le_two_mul f g (cosetSum 𝒞)
      dsimp [M]
      nlinarith
    · simp only [↓reduceIte] at hL2_g𝒞 ⊢
      have htri := symExpect_sub_sq_le_two_mul (fun π ↦ 1 - f π) (fun π ↦ 1 - g π) (cosetSum 𝒞)
      have hsub : symExpect (fun π ↦ ((1 - f π) - (1 - g π)) ^ 2) =
          symExpect (fun π ↦ (f π - g π) ^ 2) :=
        congrArg symExpect (funext fun π ↦ by ring)
      rw [hsub] at htri
      dsimp [M]
      nlinarith
  · push Not at hnN
    have hlt_Nfac : C₂ * ε < 1 / (N.factorial : ℝ) := by
      have h1 : ε ≤ 1 / (2 * C₂ * (N.factorial : ℝ)) :=
        hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : C₂ * ε ≤ 1 / (2 * (N.factorial : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hC₂.le
        have hsimp : C₂ * (1 / (2 * C₂ * (N.factorial : ℝ))) = 1 / (2 * (N.factorial : ℝ)) := by
          field_simp [hC₂.ne', hNfac_pos.ne']
        linarith
      have hhalf : 1 / (2 * (N.factorial : ℝ)) < 1 / (N.factorial : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hNfac_pos]
        linarith
      linarith
    have hnfac_le : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hlt_nfac : symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) < 1 / (n.factorial : ℝ) := by
      have hinv : 1 / (N.factorial : ℝ) ≤ 1 / (n.factorial : ℝ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos n)) hnfac_le
      linarith
    have hgBool : IsBooleanValued g := isBooleanValued_of_symProb_lt_inv_factorial hlt_nfac
    have hgLin : IsPermLinear g := isPermLinear_int_affine e eMat
    refine Or.inl ⟨g, thm_efp hgBool hgLin, ?_⟩
    have hC₂M : C₂ ≤ M := by dsimp [M]; nlinarith
    nlinarith

end Helpers

/-! ### Main Theorems for Linear Functions Close to Boolean in $L_2$ -/

section L2MainTheorems

/-- Direct $L_2$ structure theorem for linear functions on $S_n$: every linear function $f$ that
is $\varepsilon$-close to Boolean in $L_2$ with $\mathbb{E}[f] \le 1 / 2$ is $O(\varepsilon)$-close
in $L_2$ to `cosetSum 𝒞` for some $\varepsilon$-disjoint coset family $\mathcal{C}$. -/
theorem thm_main_2_direct :
    ∃ L K : ℝ, 0 < L ∧ 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL2 ε f → symExpect f ≤ 1 / 2 →
        ∃ 𝒞 : Finset (Fin n × Fin n),
          IsEpsDisjointCosetFamily L ε 𝒞 ∧
          symExpect (fun π ↦ (f π - cosetSum 𝒞 π) ^ 2) ≤ K * ε := by
  obtain ⟨ε₀, L, M, hε₀_pos, hL1, hM_pos, hstruct⟩ := l2_approx_dictator_or_cosetSum
  have hL_pos : 0 < L := by linarith
  obtain ⟨K_cd, hK_cd_pos, hcd⟩ := lem_constant_or_dictator L hL_pos
  let ε₁ : ℝ := min ε₀ (min (1 / (36 * M)) (1 / (16 * K_cd ^ 2)))
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    exact lt_min hε₀_pos (lt_min (by positivity) (by positivity))
  let K : ℝ := max (2 + 2 / ε₁) (2 * M + 8 * K_cd ^ 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 + 2 / ε₁) (le_max_left _ _)
  refine ⟨L, K, hL_pos, hK_pos, fun n _ f ε hLin hBool hExp ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hBool.nonneg
  by_cases hε_gt : ε₁ < ε
  · refine ⟨∅, isEpsDisjointCosetFamily_empty hL_pos hε_nn, ?_⟩
    have hpt : ∀ π : Equiv.Perm (Fin n),
        (f π - cosetSum (∅ : Finset (Fin n × Fin n)) π) ^ 2 ≤
          2 * distZeroOne (f π) ^ 2 + 2 := fun π ↦ by
      simp only [cosetSum_empty, Pi.zero_apply, sub_zero]
      have hr : roundZeroOne (f π) ^ 2 ≤ 1 := by
        rcases roundZeroOne_mem (f π) with h | h <;> rw [h] <;> norm_num
      have hsq : f π ^ 2 ≤ 2 * (f π - roundZeroOne (f π)) ^ 2 + 2 * roundZeroOne (f π) ^ 2 := by
        nlinarith [sq_nonneg ((f π - roundZeroOne (f π)) - roundZeroOne (f π))]
      rw [sub_roundZeroOne_sq] at hsq
      linarith
    have hL2 : symExpect (fun π ↦ (f π - cosetSum (∅ : Finset (Fin n × Fin n)) π) ^ 2) ≤
        2 * ε + 2 := by
      calc
        symExpect (fun π ↦ (f π - cosetSum (∅ : Finset (Fin n × Fin n)) π) ^ 2)
            ≤ symExpect (fun π ↦ 2 * distZeroOne (f π) ^ 2 + 2) := symExpect_mono hpt
        _ = 2 * symExpect (fun π ↦ distZeroOne (f π) ^ 2) + 2 := by
            rw [symExpect_add, symExpect_smul, symExpect_const]
        _ ≤ 2 * ε + 2 := by linarith [isCloseToBooleanL2_iff.mp hBool]
    have h1_lt : 1 < ε / ε₁ := (one_lt_div hε₁_pos).mpr hε_gt
    have hK_le : 2 + 2 / ε₁ ≤ K := le_max_left _ _
    have h2_le : 2 * ε + 2 ≤ (2 + 2 / ε₁) * ε := by
      have : 2 * (ε / ε₁) = (2 / ε₁) * ε := by ring
      linarith
    nlinarith
  · push Not at hε_gt
    have hε_le0 : ε ≤ ε₀ := hε_gt.trans (min_le_left _ _)
    have hM_le_K : M ≤ K := by
      have h1 : 2 * M + 8 * K_cd ^ 2 ≤ K := le_max_right _ _
      nlinarith
    rcases hstruct n f ε hLin hBool hε_le0 with ⟨H, hH, hL2⟩ | ⟨𝒞, flip, h𝒞, hL2⟩
    · obtain ⟨𝒞, h𝒞, rfl⟩ := IsPermDictator.exists_isEpsDisjointCosetFamily hH hL1 hε_nn
      exact ⟨𝒞, h𝒞, hL2.trans (mul_le_mul_of_nonneg_right hM_le_K hε_nn)⟩
    · cases flip
      · simp only [Bool.false_eq_true, ↓reduceIte] at hL2
        exact ⟨𝒞, h𝒞, hL2.trans (mul_le_mul_of_nonneg_right hM_le_K hε_nn)⟩
      · simp only [↓reduceIte] at hL2
        have hMε_le : M * ε ≤ 1 / 36 := by
          have h1 : ε ≤ 1 / (36 * M) := hε_gt.trans ((min_le_right _ _).trans (min_le_left _ _))
          have h2 := mul_le_mul_of_nonneg_left h1 hM_pos.le
          have h3 : M * (1 / (36 * M)) = 1 / 36 := by field_simp [hM_pos.ne']
          linarith
        have hsqrt_le : Real.sqrt (M * ε) ≤ 1 / 6 := by
          calc
            Real.sqrt (M * ε) ≤ Real.sqrt (1 / 36) := Real.sqrt_le_sqrt hMε_le
            _ = 1 / 6 := by
                rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        have hExp_ge : 1 / 3 ≤ symExpect (cosetSum 𝒞) := by
          have hsub := symExpect_sub_sqrt_le (mul_nonneg hM_pos.le hε_nn) hL2
          rw [symExpect_one_sub] at hsub
          linarith
        have hSq_ge : 1 / 3 ≤ symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) :=
          hExp_ge.trans (symExpect_cosetSum_le_sq 𝒞)
        let δc : ℝ := 1 / (4 * K_cd)
        have hδc_pos : 0 < δc := by dsimp [δc]; positivity
        have hsqrt_δc : Real.sqrt ε ≤ δc := by
          have h1 : ε ≤ 1 / (16 * K_cd ^ 2) :=
            hε_gt.trans ((min_le_right _ _).trans (min_le_right _ _))
          calc
            Real.sqrt ε ≤ Real.sqrt (1 / (16 * K_cd ^ 2)) := Real.sqrt_le_sqrt h1
            _ = δc := by
                rw [show (1 / (16 * K_cd ^ 2) : ℝ) = δc ^ 2 by dsimp [δc]; ring,
                  Real.sqrt_sq hδc_pos.le]
        rcases hcd n ε δc 𝒞 h𝒞 hsqrt_δc with ⟨_, hsmall⟩ | ⟨H, hH, _, hH_L2⟩
        · exfalso
          have hKδ : K_cd * δc = 1 / 4 := by dsimp [δc]; field_simp [hK_cd_pos.ne']
          linarith
        · have hH'_dict : IsPermDictator (fun π ↦ 1 - H π) := hH.one_sub
          obtain ⟨𝒞', h𝒞', h𝒞'_eq⟩ :=
            IsPermDictator.exists_isEpsDisjointCosetFamily hH'_dict hL1 hε_nn
          refine ⟨𝒞', h𝒞', ?_⟩
          have hrew : (fun π ↦ (f π - cosetSum 𝒞' π) ^ 2) = fun π ↦ ((1 - f π) - H π) ^ 2 := by
            ext π
            have hπ : cosetSum 𝒞' π = 1 - H π := (congrFun h𝒞'_eq π).symm
            rw [hπ]; ring
          rw [hrew]
          have htri := symExpect_sub_sq_le_two_mul (fun π ↦ 1 - f π) (cosetSum 𝒞) H
          have hdiv_eq : K_cd * (ε / δc) = 4 * K_cd ^ 2 * ε := by
            dsimp [δc]; field_simp [hK_cd_pos.ne']
          have hK_right : 2 * M + 8 * K_cd ^ 2 ≤ K := le_max_right _ _
          nlinarith

/-- Converse $L_2$ structure theorem: the coset sum of every $(L, \varepsilon)$-disjoint coset
family is $O_L(\varepsilon)$-close to Boolean in $L_2$. -/
theorem thm_main_2_converse (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (ε : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L ε 𝒞 →
        IsCloseToBooleanL2 (K * ε) (cosetSum 𝒞) := by
  obtain ⟨K, hK, hconv⟩ := lem_sum_of_cosets_converse L hL
  exact ⟨K, hK, fun n _ ε 𝒞 h𝒞 ↦ (hconv n ε 𝒞 h𝒞).2⟩

/-- Disproof of the literal Hamming-distance conclusion $\Pr[f \neq g] = O(\varepsilon / \delta)$
for real linear functions close to Boolean in $L_2$: for every $n \ge 2$ and every $K, C > 0$, a
uniformly perturbed coordinate dictator satisfies all hypotheses while disagreeing with every
permutation dictator on all of $S_n$. -/
theorem thm_main_2a_literal_false (n : ℕ) (hn : 2 ≤ n) (K C : ℝ) (hK : 0 < K) (hC : 0 < C) :
    ∃ (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
      0 < ε ∧ 0 < δ ∧
      IsPermLinear f ∧ IsCloseToBooleanL2 ε f ∧
      δ ≤ symExpect f ∧ symExpect f ≤ 1 - δ ∧
      K * Real.sqrt ε ≤ δ ∧
      ∀ g : Equiv.Perm (Fin n) → ℝ, IsPermDictator g →
        C * (ε / δ) < symProb (fun π ↦ f π ≠ g π) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨i₀⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let δ : ℝ := 1 / (n : ℝ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := min (1 / 4) (min (δ / K) (Real.sqrt (δ / (2 * C))))
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) (lt_min (div_pos hδ_pos hK) (Real.sqrt_pos.mpr (by positivity)))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_δK : η ≤ δ / K := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_sqrt : η ≤ Real.sqrt (δ / (2 * C)) := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := η ^ 2
  let f : Equiv.Perm (Fin n) → ℝ := fun π ↦ (1 - 2 * η) * permCoord i₀ i₀ π + η
  have hExp_f : symExpect f = 1 / (n : ℝ) + η * (1 - 2 / (n : ℝ)) := by
    dsimp [f]
    rw [symExpect_add, symExpect_smul, symExpect_const, symExpect_permCoord, Fintype.card_fin]
    ring
  have h1_sub_2n : 0 ≤ 1 - 2 / (n : ℝ) := by
    have : 2 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge2
    linarith
  refine ⟨f, ε, δ, sq_pos_of_pos hη_pos, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((isPermLinear_permCoord i₀ i₀).smul (1 - 2 * η)).add (isPermLinear_const η)
  · rw [isCloseToBooleanL2_iff]
    refine (symExpect_mono (g := fun _ ↦ ε) fun π ↦ ?_).trans_eq (symExpect_const ε)
    have hdist : distZeroOne (f π) ≤ η := by
      rcases isBooleanValued_iff.mp (isBooleanValued_permCoord i₀ i₀) π with h0 | h1
      · have hval : f π = η := by dsimp [f]; rw [h0]; ring
        rw [hval]
        exact (distZeroOne_le_abs η).trans_eq (abs_of_pos hη_pos)
      · have hval : f π = 1 - η := by dsimp [f]; rw [h1]; ring
        rw [hval, distZeroOne_one_sub]
        exact (distZeroOne_le_abs η).trans_eq (abs_of_pos hη_pos)
    exact pow_le_pow_left₀ (distZeroOne_nonneg (f π)) hdist 2
  · rw [hExp_f]; dsimp [δ]; nlinarith
  · rw [hExp_f]; dsimp [δ]
    have hdiff : 1 - 1 / (n : ℝ) - (1 / (n : ℝ) + η * (1 - 2 / (n : ℝ))) =
        (1 - η) * (1 - 2 / (n : ℝ)) := by ring
    nlinarith
  · have hsq : Real.sqrt ε = η := Real.sqrt_sq hη_pos.le
    rw [hsq]
    exact (le_div_iff₀ hK).mp hη_le_δK |> fun h ↦ by linarith
  · intro g hg
    have hne : ∀ π : Equiv.Perm (Fin n), f π ≠ g π := fun π ↦ by
      have hfval : f π = η ∨ f π = 1 - η := by
        rcases isBooleanValued_iff.mp (isBooleanValued_permCoord i₀ i₀) π with h0 | h1
        · exact Or.inl (by dsimp [f]; rw [h0]; ring)
        · exact Or.inr (by dsimp [f]; rw [h1]; ring)
      rcases hfval with hf | hf <;> rcases isBooleanValued_iff.mp hg.isBooleanValued π with h0 | h1
      all_goals linarith
    have hprob1 : symProb (fun π ↦ f π ≠ g π) = 1 := by
      have heq : (fun π : Equiv.Perm (Fin n) ↦ f π ≠ g π) = fun _ ↦ True :=
        funext fun π ↦ propext ⟨fun _ ↦ trivial, fun _ ↦ hne π⟩
      rw [heq, symProb_true]
    rw [hprob1]
    have hε_le : ε ≤ δ / (2 * C) := by
      have hsq := pow_le_pow_left₀ hη_pos.le hη_le_sqrt 2
      rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ δ / (2 * C))] at hsq
    have hlt : C * (ε / δ) ≤ 1 / 2 := by
      have h1 : ε / δ ≤ 1 / (2 * C) := by
        rw [div_le_iff₀ hδ_pos]
        have : (1 / (2 * C)) * δ = δ / (2 * C) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hC.le
      have h3 : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC.ne']
      linarith
    linarith

/-- Sharp $L_2$ dictator approximation for linear functions on $S_n$ close to Boolean in $L_2$:
if $f$ is linear, $\varepsilon$-close to Boolean in $L_2$, and satisfies
$\delta \le \mathbb{E}[f] \le 1 - \delta$ with $\delta \ge K \sqrt{\varepsilon}$, then
$\mathbb{E}[(f - g)^2] \le C (\varepsilon / \delta)$ for some permutation dictator $g$. -/
theorem thm_main_2a :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
        IsPermLinear f → IsCloseToBooleanL2 ε f →
        δ ≤ symExpect f → symExpect f ≤ 1 - δ →
        K * Real.sqrt ε ≤ δ →
        ∃ g : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator g ∧
          symExpect (fun π ↦ (f π - g π) ^ 2) ≤ C * (ε / δ) := by
  obtain ⟨ε₀, L, M, hε₀_pos, hL1, hM_pos, hstruct⟩ := l2_approx_dictator_or_cosetSum
  have hL_pos : 0 < L := by linarith
  obtain ⟨K_cd, hK_cd_pos, hcd⟩ := lem_constant_or_dictator L hL_pos
  let K : ℝ := max (1 / (2 * Real.sqrt ε₀)) (max (2 * Real.sqrt M) (3 * K_cd))
  let C : ℝ := 2 * M + 6 * K_cd ^ 2
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * K_cd)
      ((le_max_right _ _).trans (le_max_right _ _))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hmain_le_half :
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
        IsPermLinear f → IsCloseToBooleanL2 ε f →
        δ ≤ symExpect f → symExpect f ≤ 1 / 2 →
        K * Real.sqrt ε ≤ δ →
        ∃ g : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator g ∧
          symExpect (fun π ↦ (f π - g π) ^ 2) ≤ C * (ε / δ) := by
    intro n _ f ε δ hLin hBool hδ_le hExp_half hKδ
    have hε_nn : 0 ≤ ε := hBool.nonneg
    have hδ_nn : 0 ≤ δ := (mul_nonneg hK_pos.le (Real.sqrt_nonneg ε)).trans hKδ
    have hδ_half : δ ≤ 1 / 2 := hδ_le.trans hExp_half
    by_cases hδ0 : δ = 0
    · subst hδ0
      have hsqrt0 : Real.sqrt ε = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hKδ hK_pos) (Real.sqrt_nonneg ε)
      have hε0 : ε = 0 := by
        have := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt0
        simpa [Real.sq_sqrt hε_nn] using this
      subst hε0
      have hfBool : IsBooleanValued f := isBooleanValued_iff.mpr fun π ↦ by
        have h0 := eq_zero_of_symExpect_nonneg_le_zero
          (fun σ ↦ sq_nonneg (distZeroOne (f σ))) (isCloseToBooleanL2_iff.mp hBool) π
        exact distZeroOne_eq_zero_iff.mp (sq_eq_zero_iff.mp h0)
      refine ⟨f, thm_efp hfBool hLin, ?_⟩
      simp [symExpect_const]
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
      have hε_le_div : ε ≤ ε / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith
      have hε_le0 : ε ≤ ε₀ := by
        have hK1 : 1 / (2 * Real.sqrt ε₀) ≤ K := le_max_left _ _
        have hsqrt_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀_pos
        have h1 : (1 / (2 * Real.sqrt ε₀)) * Real.sqrt ε ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_right hK1 (Real.sqrt_nonneg ε)).trans (hKδ.trans hδ_half)
        have h2 : Real.sqrt ε ≤ Real.sqrt ε₀ := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt ε₀)
          have hsimp : (2 * Real.sqrt ε₀) * ((1 / (2 * Real.sqrt ε₀)) * Real.sqrt ε) =
              Real.sqrt ε := by field_simp [hsqrt_pos.ne']
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ε) h2 2
        rwa [Real.sq_sqrt hε_nn, Real.sq_sqrt hε₀_pos.le] at hsq
      have hsqrtM_le : Real.sqrt (M * ε) ≤ δ / 2 := by
        have hK2 : 2 * Real.sqrt M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
        rw [Real.sqrt_mul hM_pos.le]
        have h1 := (mul_le_mul_of_nonneg_right hK2 (Real.sqrt_nonneg ε)).trans hKδ
        linarith
      let δ' : ℝ := δ / (3 * K_cd)
      have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
      have hsqrt_δ' : Real.sqrt ε ≤ δ' := by
        have hK3 : 3 * K_cd ≤ K := (le_max_right _ _).trans (le_max_right _ _)
        have h1 := (mul_le_mul_of_nonneg_right hK3 (Real.sqrt_nonneg ε)).trans hKδ
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * K_cd)).mpr (by linarith)
      have hKδ'_eq : K_cd * δ' = δ / 3 := by dsimp [δ']; field_simp [hK_cd_pos.ne']
      have hKdiv_eq : K_cd * (ε / δ') = 3 * K_cd ^ 2 * (ε / δ) := by
        dsimp [δ']; field_simp [hK_cd_pos.ne', hδ_pos.ne']
      rcases hstruct n f ε hLin hBool hε_le0 with ⟨H, hH, hL2⟩ | ⟨𝒞, flip, h𝒞, hL2⟩
      · refine ⟨H, hH, ?_⟩
        dsimp [C]
        nlinarith [div_nonneg hε_nn hδ_pos.le]
      · cases flip
        · simp only [Bool.false_eq_true, ↓reduceIte] at hL2
          have hExp_ge : δ / 2 ≤ symExpect (cosetSum 𝒞) := by
            have hsub := symExpect_sub_sqrt_le (mul_nonneg hM_pos.le hε_nn) hL2
            linarith
          have hSq_ge : δ / 2 ≤ symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) :=
            hExp_ge.trans (symExpect_cosetSum_le_sq 𝒞)
          rcases hcd n ε δ' 𝒞 h𝒞 hsqrt_δ' with ⟨_, hsmall⟩ | ⟨H, hH, _, hH_L2⟩
          · exfalso; linarith
          · refine ⟨H, hH, ?_⟩
            have htri := symExpect_sub_sq_le_two_mul f (cosetSum 𝒞) H
            dsimp [C]
            nlinarith
        · simp only [↓reduceIte] at hL2
          have hExp_ge : 1 / 4 ≤ symExpect (cosetSum 𝒞) := by
            have hsub := symExpect_sub_sqrt_le (mul_nonneg hM_pos.le hε_nn) hL2
            rw [symExpect_one_sub] at hsub
            linarith
          have hSq_ge : 1 / 4 ≤ symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) :=
            hExp_ge.trans (symExpect_cosetSum_le_sq 𝒞)
          rcases hcd n ε δ' 𝒞 h𝒞 hsqrt_δ' with ⟨_, hsmall⟩ | ⟨H, hH, _, hH_L2⟩
          · exfalso; linarith
          · refine ⟨fun π ↦ 1 - H π, hH.one_sub, ?_⟩
            have hrew : (fun π ↦ (f π - (1 - H π)) ^ 2) = fun π ↦ ((1 - f π) - H π) ^ 2 := by
              ext π; ring
            rw [hrew]
            have htri := symExpect_sub_sq_le_two_mul (fun π ↦ 1 - f π) (cosetSum 𝒞) H
            dsimp [C]
            nlinarith
  refine ⟨K, C, hK_pos, hC_pos, fun n _ f ε δ hLin hBool hδ1 hδ2 hKδ ↦ ?_⟩
  by_cases hhalf : symExpect f ≤ 1 / 2
  · exact hmain_le_half n f ε δ hLin hBool hδ1 hhalf hKδ
  · push Not at hhalf
    have : Nonempty (Fin n) := ⟨0⟩
    have hExp' : symExpect (fun π ↦ 1 - f π) = 1 - symExpect f := symExpect_one_sub f
    obtain ⟨g', hg', hL2'⟩ := hmain_le_half n (fun π ↦ 1 - f π) ε δ
      hLin.one_sub hBool.one_sub (by linarith) (by linarith) hKδ
    refine ⟨fun π ↦ 1 - g' π, hg'.one_sub, ?_⟩
    have hrew : (fun π ↦ (f π - (1 - g' π)) ^ 2) = fun π ↦ ((1 - f π) - g' π) ^ 2 := by
      ext π; ring
    rwa [hrew]

end L2MainTheorems

/-! ### Main Theorems for Boolean Functions Close to Linear in $L_2$ -/

section BooleanMainTheorems

/-- Direct $L_2$ structure theorem for Boolean functions on $S_n$: every $\{0, 1\}$-valued function
$f$ that is $\varepsilon$-close to linear in $L_2$ with $\mathbb{E}[f] \le 1 / 2$ is
$O(\varepsilon)$-close in Hamming distance to `cosetUnion 𝒞` for some $\varepsilon$-disjoint coset
family $\mathcal{C}$. -/
theorem thm_main_1_direct :
    ∃ L K : ℝ, 0 < L ∧ 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsBooleanValued f → IsCloseToLinear ε f → symExpect f ≤ 1 / 2 →
        ∃ 𝒞 : Finset (Fin n × Fin n),
          IsEpsDisjointCosetFamily L ε 𝒞 ∧
          symProb (fun π ↦ f π ≠ cosetUnion 𝒞 π) ≤ K * ε := by
  obtain ⟨L, K₂, hL, hK₂, hmain2⟩ := thm_main_2_direct
  refine ⟨L, 2 + 2 * K₂, hL, by positivity, fun n _ f ε hfBool hfLin hfExp ↦ ?_⟩
  obtain ⟨F, hFLin, hFExp, hFL2⟩ := hfLin.exists_mean_eq
  have hFBool : IsCloseToBooleanL2 ε F := isCloseToBooleanL2_of_boolean_L2 hfBool hFL2
  obtain ⟨𝒞, h𝒞, hF𝒞⟩ := hmain2 n F ε hFLin hFBool (hFExp.trans_le hfExp)
  refine ⟨𝒞, h𝒞, ?_⟩
  have hprob_le_sum : symProb (fun π ↦ f π ≠ cosetUnion 𝒞 π) ≤
      symProb (fun π ↦ f π ≠ cosetSum 𝒞 π) := by
    refine symProb_mono fun π hne heq ↦ hne ?_
    rw [cosetUnion_eq_roundZeroOne_cosetSum, ← heq]
    rcases isBooleanValued_iff.mp hfBool π with h | h <;> simp [h]
  have hprob_le_L2 : symProb (fun π ↦ f π ≠ cosetSum 𝒞 π) ≤
      symExpect (fun π ↦ (f π - cosetSum 𝒞 π) ^ 2) := by
    rw [symProb_def]
    refine symExpect_mono fun π ↦ ?_
    split_ifs with hne
    · rw [cosetSum_eq_natCast_card_filter] at hne ⊢
      let k : ℕ := (𝒞.filter fun p ↦ π p.1 = p.2).card
      rcases isBooleanValued_iff.mp hfBool π with h0 | h1
      · rw [h0] at hne ⊢
        have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hne (by simp [k, hk0])
        have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      · rw [h1] at hne ⊢
        rcases show k = 0 ∨ 2 ≤ k by
            have hk1 : k ≠ 1 := fun hk1 ↦ hne (by simp [k, hk1])
            omega
          with hk0 | hk2
        · simp [k, hk0]
        · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith
    · exact sq_nonneg _
  have htri := symExpect_sub_sq_le_two_mul f F (cosetSum 𝒞)
  linarith

/-- Converse $L_2$ structure theorem for Boolean functions: the coset union of every
$(L, \varepsilon)$-disjoint coset family is $O_L(\varepsilon)$-close to linear in $L_2$. -/
theorem thm_main_1_converse (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (ε : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L ε 𝒞 →
        IsCloseToLinear (K * ε) (cosetUnion 𝒞) := by
  obtain ⟨K, hK, hconv2⟩ := thm_main_2_converse L hL
  refine ⟨K, hK, fun n _ ε 𝒞 h𝒞 ↦ ?_⟩
  refine isCloseToLinear_iff.mpr ⟨cosetSum 𝒞, isPermLinear_cosetSum 𝒞, ?_⟩
  have heq : (fun π : Equiv.Perm (Fin n) ↦ (cosetUnion 𝒞 π - cosetSum 𝒞 π) ^ 2) =
      fun π ↦ distZeroOne (cosetSum 𝒞 π) ^ 2 := by
    ext π
    rw [cosetUnion_eq_roundZeroOne_cosetSum,
      show (roundZeroOne (cosetSum 𝒞 π) - cosetSum 𝒞 π) ^ 2 =
        (cosetSum 𝒞 π - roundZeroOne (cosetSum 𝒞 π)) ^ 2 by ring,
      sub_roundZeroOne_sq]
  rw [heq]
  exact isCloseToBooleanL2_iff.mp (hconv2 n ε 𝒞 h𝒞)

/-- Dictator approximation for Boolean functions on $S_n$ close to linear in $L_2$: if
$f : S_n \to \{0, 1\}$ is $\varepsilon$-close to linear and satisfies
$\delta \le \mathbb{E}[f] \le 1 - \delta$ with $\delta \ge K \sqrt{\varepsilon}$, then
$\Pr[f \neq g] \le C (\varepsilon / \delta)$ for some permutation dictator $g$. -/
theorem thm_main_1a :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
        IsBooleanValued f → IsCloseToLinear ε f →
        δ ≤ symExpect f → symExpect f ≤ 1 - δ →
        K * Real.sqrt ε ≤ δ →
        ∃ g : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator g ∧
          symProb (fun π ↦ f π ≠ g π) ≤ C * (ε / δ) := by
  obtain ⟨K, C₂, hK, hC₂, hmain2a⟩ := thm_main_2a
  refine ⟨K, 2 + 2 * C₂, hK, by positivity, fun n _ f ε δ hfBool hfLin hδ1 hδ2 hKδ ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hfLin.nonneg
  have hδ_nn : 0 ≤ δ := (mul_nonneg hK.le (Real.sqrt_nonneg ε)).trans hKδ
  have hδ_half : δ ≤ 1 / 2 := by linarith
  obtain ⟨F, hFLin, hFExp, hFL2⟩ := hfLin.exists_mean_eq
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hsqrt0 : Real.sqrt ε = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hKδ hK) (Real.sqrt_nonneg ε)
    have hε0 : ε = 0 := by
      have := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt0
      simpa [Real.sq_sqrt hε_nn] using this
    subst hε0
    have hf_eq_F : f = F := funext fun π ↦ by
      have h0 := eq_zero_of_symExpect_nonneg_le_zero (fun σ ↦ sq_nonneg (f σ - F σ)) hFL2 π
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    refine ⟨f, thm_efp hfBool (hf_eq_F ▸ hFLin), ?_⟩
    simp [symProb_false]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
    have hFBool : IsCloseToBooleanL2 ε F := isCloseToBooleanL2_of_boolean_L2 hfBool hFL2
    obtain ⟨g, hg, hFg⟩ := hmain2a n F ε δ hFLin hFBool (hFExp.symm ▸ hδ1) (hFExp.symm ▸ hδ2) hKδ
    refine ⟨g, hg, ?_⟩
    rw [← hfBool.symExpect_sub_sq_eq_symProb_ne hg.isBooleanValued]
    have htri := symExpect_sub_sq_le_two_mul f F g
    have hε_le_div : ε ≤ ε / δ := by rw [le_div_iff₀ hδ_pos]; nlinarith
    linarith

end BooleanMainTheorems

end Papers.arxiv_2107_07833
