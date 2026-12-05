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
import Papers.arxiv_2107_07833.L0Sparse
import Papers.arxiv_2107_07833.SumOfCosets

/-!
# Main $L_0$ Structural and Dictator Approximation Theorems on $S_n$

Formalization of Section 3.4 and the corresponding Section 1 main theorems for $L_0$ nearly
Boolean linear functions on `Equiv.Perm (Fin n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.thm_main_3_direct`: direct structural approximation of an $L_0$
  nearly Boolean linear function $f$ with $\Pr[f = 1] \le 1/2$ by the coset sum of an
  $\varepsilon$-disjoint coset family.
- `Papers.arxiv_2107_07833.thm_main_3_converse`: converse $L_0$ Boolean-closeness of the coset
  sum of any $\varepsilon$-disjoint coset family.
- `Papers.arxiv_2107_07833.thm_main_3a`: dictator approximation with $O(\varepsilon / \delta)$
  $L_0$ error for $L_0$ nearly Boolean linear functions satisfying
  $\delta \le \Pr[f = 1] \le 1 - \delta$ and $\delta \ge K \sqrt{\varepsilon}$.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 1 (`\label{thm:main-3}`, lines 142–146) and Section 3.4 (`\label{sec:L0-main}`,
    lines 935–951): `thm_main_3_direct`, `thm_main_3_converse`.
  - Section 1 (`\label{thm:main-3a}`, lines 172–175) and Section 3.4 (`\label{sec:L0-main}`,
    lines 953–963): `thm_main_3a`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Private Probability, Rescaling, and Core Approximation Helpers -/

section Helpers

private theorem symProb_ne_triangle {n : ℕ} (f g h : Equiv.Perm (Fin n) → ℝ) :
    symProb (fun π ↦ f π ≠ h π) ≤
      symProb (fun π ↦ f π ≠ g π) + symProb (fun π ↦ g π ≠ h π) :=
  (symProb_mono fun π hne ↦ by
    by_cases hfg : f π = g π
    · exact Or.inr (hfg ▸ hne)
    · exact Or.inl hfg).trans (symProb_or_le _ _)

private theorem symProb_one_sub_ne_eq {n : ℕ} (f h : Equiv.Perm (Fin n) → ℝ) :
    symProb (fun π ↦ f π ≠ 1 - h π) = symProb (fun π ↦ 1 - f π ≠ h π) := by
  congr 1; ext π
  exact ⟨fun hne heq ↦ hne (by linarith), fun hne heq ↦ hne (by linarith)⟩

private theorem symProb_one_sub_ne_one_sub {n : ℕ} (f g : Equiv.Perm (Fin n) → ℝ) :
    symProb (fun π ↦ 1 - f π ≠ 1 - g π) = symProb (fun π ↦ f π ≠ g π) := by
  congr 1; ext π
  exact ⟨fun hne heq ↦ hne (by linarith), fun hne heq ↦ hne (by linarith)⟩

private theorem isBooleanValued_of_isCloseToBooleanL0_lt_inv_factorial {n : ℕ}
    {f : Equiv.Perm (Fin n) → ℝ} {ε : ℝ}
    (hclose : IsCloseToBooleanL0 ε f) (hε : ε < 1 / (n.factorial : ℝ)) :
    IsBooleanValued f := by
  classical
  refine isBooleanValued_iff.mpr fun π ↦ ?_
  by_contra hnot
  push Not at hnot
  have hcard_pos :
      1 ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ f σ ≠ 0 ∧ f σ ≠ 1).card :=
    Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
  have hprob_ge : (1 : ℝ) / (n.factorial : ℝ) ≤ symProb (fun σ ↦ f σ ≠ 0 ∧ f σ ≠ 1) := by
    rw [symProb_eq_card_filter_div, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 :
        (1 : ℝ) ≤ ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          f σ ≠ 0 ∧ f σ ≠ 1).card : ℝ) := by exact_mod_cast hcard_pos
    convert h1
  have := isCloseToBooleanL0_iff.mp hclose
  linarith

private theorem isEpsDisjointCosetFamily_rescale {n : ℕ} {L C ε : ℝ}
    {𝒞 : Finset (Fin n × Fin n)} (hε : 0 ≤ ε) (h𝒞 : IsEpsDisjointCosetFamily L (C * ε) 𝒞) :
    IsEpsDisjointCosetFamily (max 1 (max L (L * C))) ε 𝒞 := by
  obtain ⟨hL, _, hcard, hpairs⟩ := isEpsDisjointCosetFamily_iff.mp h𝒞
  have hL_le : L ≤ max 1 (max L (L * C)) := (le_max_left L _).trans (le_max_right 1 _)
  have hLC_le : L * C ≤ max 1 (max L (L * C)) := (le_max_right L _).trans (le_max_right 1 _)
  refine isEpsDisjointCosetFamily_iff.mpr ⟨lt_of_lt_of_le hL hL_le, hε, ?_, ?_⟩
  · exact hcard.trans (mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg n))
  · refine hpairs.trans ?_
    rw [← mul_assoc L C ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC_le hε) (sq_nonneg _)

/-- Combined small-$\varepsilon$ structural core: for $\varepsilon \le \varepsilon_0$ and
$\Pr[f = 1] \le 1/2$, either $f$ is $O(\varepsilon)$-close in $L_0$ to a permutation dictator,
or $f$ is $O(\varepsilon)$-close in $L_0$ to `cosetSum 𝒞` for an $(L', \varepsilon)$-disjoint
coset family $\mathcal{C}$. -/
private theorem l0_small_eps_core :
    ∃ (ε₀ L' M K_cod : ℝ),
      0 < ε₀ ∧ 1 ≤ L' ∧ 0 < M ∧ 0 < K_cod ∧
      (∀ (n : ℕ) [NeZero n] (ε δ : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L' ε 𝒞 → Real.sqrt ε ≤ δ →
        (symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) ≤ K_cod * δ ∧
          symExpect (fun π ↦ cosetSum 𝒞 π ^ 2) ≤ K_cod * δ) ∨
        (∃ H : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator H ∧
          symProb (fun π ↦ cosetSum 𝒞 π ≠ H π) ≤ K_cod * (ε / δ) ∧
          symExpect (fun π ↦ (cosetSum 𝒞 π - H π) ^ 2) ≤ K_cod * (ε / δ))) ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL0 ε f → symProb (fun π ↦ f π = 1) ≤ 1 / 2 →
        ε ≤ ε₀ →
        (∃ H : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator H ∧ symProb (fun π ↦ f π ≠ H π) ≤ M * ε) ∨
        (∃ 𝒞 : Finset (Fin n × Fin n),
          IsEpsDisjointCosetFamily L' ε 𝒞 ∧
          symProb (fun π ↦ f π ≠ cosetSum 𝒞 π) ≤ M * ε) := by
  obtain ⟨C₁, C₂, _, hC₂, hsparse⟩ := lem_l0_sparse
  obtain ⟨N_soc, ε₀_soc, L_soc, K_soc, hε₀_soc, _, hK_soc, hsoc⟩ := lem_sum_of_cosets_direct C₁
  let L' : ℝ := max 1 (max L_soc (L_soc * C₂))
  have hL'_ge1 : 1 ≤ L' := le_max_left 1 _
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'_ge1
  obtain ⟨K_cod, hK_cod, hcod⟩ := lem_constant_or_dictator L' hL'_pos
  let M₀ : ℝ := C₂ + K_soc * C₂
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let δ₀ : ℝ := min (1 / (6 * K_cod)) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) zero_lt_one
  let M : ℝ := M₀ + K_cod / δ₀
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let ε₀ : ℝ :=
    min (ε₀_soc / C₂) (min (1 / (6 * M₀)) (min (δ₀ ^ 2) (1 / ((N_soc.factorial : ℝ) + 1))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε₀, L', M, K_cod, hε₀_pos, hL'_ge1, hM_pos, hK_cod, hcod,
    fun n _ f ε hlin hclose hf1 hε_le ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hclose.nonneg
  by_cases hn_small : n < N_soc
  · have hε_lt_fac : ε < 1 / (n.factorial : ℝ) := by
      have h1 : ε ≤ 1 / ((N_soc.factorial : ℝ) + 1) :=
        hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hfac_le : (n.factorial : ℝ) ≤ (N_soc.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hn_small.le
      have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hlt : (1 : ℝ) / ((N_soc.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
      linarith
    have hbool : IsBooleanValued f :=
      isBooleanValued_of_isCloseToBooleanL0_lt_inv_factorial hclose hε_lt_fac
    refine Or.inl ⟨f, thm_efp hbool hlin, ?_⟩
    simpa [symProb_false] using mul_nonneg hM_pos.le hε_nn
  push Not at hn_small
  obtain ⟨e, eMat, heVal, heCard, hfg, hgBad⟩ := hsparse n f ε hlin hclose
  let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
    (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
  have hC₂ε_le : C₂ * ε ≤ ε₀_soc :=
    (le_div_iff₀' hC₂).mp (hε_le.trans (min_le_left _ _))
  obtain ⟨𝒞, flip, h𝒞_raw, hGh, _⟩ :=
    hsoc n hn_small e eMat (C₂ * ε) hC₂ε_le heVal heCard (isCloseToBooleanL0_iff.mpr hgBad)
  have h𝒞 : IsEpsDisjointCosetFamily L' ε 𝒞 := isEpsDisjointCosetFamily_rescale hε_nn h𝒞_raw
  have hMeq : C₂ * ε + K_soc * (C₂ * ε) = M₀ * ε := by dsimp [M₀]; ring
  cases flip
  · refine Or.inr ⟨𝒞, h𝒞, ?_⟩
    have hgh : symProb (fun π ↦ g π ≠ cosetSum 𝒞 π) ≤ K_soc * (C₂ * ε) := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using hGh
    have htri := symProb_ne_triangle f g (cosetSum 𝒞)
    have hKdiv_nn : 0 ≤ (K_cod / δ₀) * ε := by positivity
    dsimp [M]; linarith
  · have h1gh : symProb (fun π ↦ 1 - g π ≠ cosetSum 𝒞 π) ≤ K_soc * (C₂ * ε) := by
      simpa only [↓reduceIte] using hGh
    have h1fg : symProb (fun π ↦ 1 - f π ≠ 1 - g π) ≤ C₂ * ε := by
      rw [symProb_one_sub_ne_one_sub]; exact hfg
    have h1fh : symProb (fun π ↦ 1 - f π ≠ cosetSum 𝒞 π) ≤ M₀ * ε := by
      have htri := symProb_ne_triangle (fun π ↦ 1 - f π) (fun π ↦ 1 - g π) (cosetSum 𝒞)
      linarith
    have hM₀ε : M₀ * ε ≤ 1 / 6 := by
      have h1 : ε ≤ 1 / (6 * M₀) := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * M₀)).mp h1
      linarith
    have hf_ne1 : 1 / 2 ≤ symProb (fun π ↦ f π ≠ 1) := by
      have hnot := symProb_not (fun π : Equiv.Perm (Fin n) ↦ f π = 1)
      linarith
    have hsub :
        symProb (fun π ↦ f π ≠ 1) ≤
          symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) + symProb (fun π ↦ 1 - f π ≠ cosetSum 𝒞 π) :=
      (symProb_mono fun π hne ↦ by
        by_cases h0 : cosetSum 𝒞 π = 0
        · exact Or.inr (by rw [h0]; exact fun heq ↦ hne (by linarith))
        · exact Or.inl h0).trans (symProb_or_le _ _)
    have hcoset_ge : 1 / 3 ≤ symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) := by linarith
    have hsqrt : Real.sqrt ε ≤ δ₀ := by
      have h1 : ε ≤ δ₀ ^ 2 :=
        hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc Real.sqrt ε ≤ Real.sqrt (δ₀ ^ 2) := Real.sqrt_le_sqrt h1
        _ = δ₀ := Real.sqrt_sq hδ₀_pos.le
    rcases hcod n ε δ₀ 𝒞 h𝒞 hsqrt with ⟨hsmall, _⟩ | ⟨H₀, hH₀, hH₀_err, _⟩
    · have hδ₀_le : δ₀ ≤ 1 / (6 * K_cod) := min_le_left _ _
      have hKδ₀ : K_cod * δ₀ ≤ 1 / 6 := by
        have h1 : K_cod * (1 / (6 * K_cod)) = 1 / 6 := by field_simp [hK_cod.ne']
        nlinarith
      linarith
    · refine Or.inl ⟨fun π ↦ 1 - H₀ π, hH₀.one_sub, ?_⟩
      rw [symProb_one_sub_ne_eq]
      have htri := symProb_ne_triangle (fun π ↦ 1 - f π) (cosetSum 𝒞) H₀
      have hmul : K_cod * (ε / δ₀) = (K_cod / δ₀) * ε := by ring
      dsimp [M]; linarith

end Helpers

/-! ### Main $L_0$ Structural Theorem (`thm:main-3`) -/

section MainThree

/-- Direct part of the $L_0$ structural theorem: every linear function $f : S_n \to \mathbb{R}$
($n \ge 1$) that is $\varepsilon$-close to Boolean in $L_0$ and satisfies $\Pr[f = 1] \le 1/2$ is
$O(\varepsilon)$-close in $L_0$ to the coset sum of an $\varepsilon$-disjoint coset family. -/
theorem thm_main_3_direct :
    ∃ L K : ℝ, 0 < L ∧ 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL0 ε f → symProb (fun π ↦ f π = 1) ≤ 1 / 2 →
        ∃ 𝒞 : Finset (Fin n × Fin n),
          IsEpsDisjointCosetFamily L ε 𝒞 ∧
          symProb (fun π ↦ f π ≠ cosetSum 𝒞 π) ≤ K * ε := by
  obtain ⟨ε₀, L', M, _, hε₀_pos, hL'_ge1, hM_pos, _, _, hcore⟩ := l0_small_eps_core
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one hL'_ge1
  let K : ℝ := max (1 / ε₀) M
  have hK_pos : 0 < K := lt_of_lt_of_le hM_pos (le_max_right _ _)
  refine ⟨L', K, hL'_pos, hK_pos, fun n _ f ε hlin hclose hf1 ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hclose.nonneg
  by_cases hε_large : ε₀ < ε
  · refine ⟨∅, isEpsDisjointCosetFamily_empty hL'_pos hε_nn, ?_⟩
    have hprob1 : symProb (fun π ↦ f π ≠ cosetSum (∅ : Finset (Fin n × Fin n)) π) ≤ 1 :=
      symProb_le_one _
    have h1_le : (1 : ℝ) ≤ (1 / ε₀) * ε := by
      have h1 : (1 : ℝ) = (1 / ε₀) * ε₀ := by field_simp [hε₀_pos.ne']
      have := mul_le_mul_of_nonneg_left hε_large.le (show 0 ≤ 1 / ε₀ by positivity)
      linarith
    have hK_ge : (1 / ε₀) * ε ≤ K * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε_nn
    linarith
  push Not at hε_large
  have hK_geM : M * ε ≤ K * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε_nn
  rcases hcore n f ε hlin hclose hf1 hε_large with ⟨H, hH, hfH⟩ | ⟨𝒞, h𝒞, hfh⟩
  · obtain ⟨𝒞, h𝒞, hHeq⟩ := IsPermDictator.exists_isEpsDisjointCosetFamily hH hL'_ge1 hε_nn
    refine ⟨𝒞, h𝒞, ?_⟩
    rw [← hHeq]
    exact hfH.trans hK_geM
  · exact ⟨𝒞, h𝒞, hfh.trans hK_geM⟩

/-- Converse part of the $L_0$ structural theorem: for every $L > 0$, the coset sum of any
$(L, \varepsilon)$-disjoint coset family is $O_L(\varepsilon)$-close to Boolean in $L_0$. -/
theorem thm_main_3_converse (L : ℝ) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] (ε : ℝ) (𝒞 : Finset (Fin n × Fin n)),
        IsEpsDisjointCosetFamily L ε 𝒞 →
        IsCloseToBooleanL0 (K * ε) (cosetSum 𝒞) := by
  obtain ⟨K, hK, hconv⟩ := lem_sum_of_cosets_converse L hL
  exact ⟨K, hK, fun n _ ε 𝒞 h𝒞 ↦ (hconv n ε 𝒞 h𝒞).1⟩

end MainThree

/-! ### Dictator Approximation Theorem (`thm:main-3a`) -/

section MainThreeA

private theorem thm_main_3a_le_half :
    ∃ K₀ C₀ : ℝ, 0 < K₀ ∧ 0 < C₀ ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
        IsPermLinear f → IsCloseToBooleanL0 ε f →
        δ ≤ symProb (fun π ↦ f π = 1) → symProb (fun π ↦ f π = 1) ≤ 1 / 2 →
        K₀ * Real.sqrt ε ≤ δ →
        ∃ g : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator g ∧
          symProb (fun π ↦ f π ≠ g π) ≤ C₀ * (ε / δ) := by
  obtain ⟨ε₀, L', M, K_cod, hε₀_pos, _, hM_pos, hK_cod, hcod, hcore⟩ := l0_small_eps_core
  let K₀ : ℝ := max (1 / (2 * Real.sqrt ε₀)) (max (Real.sqrt (2 * M)) (4 * K_cod))
  have hK₀_pos : 0 < K₀ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * K_cod)
      ((le_max_right _ _).trans (le_max_right _ _))
  let C₀ : ℝ := M + 4 * K_cod ^ 2
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨K₀, C₀, hK₀_pos, hC₀_pos, fun n _ f ε δ hlin hclose hδ_lo hf1 hKsqrt ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hclose.nonneg
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hKsqrt
  have hδ_half : δ ≤ 1 / 2 := hδ_lo.trans hf1
  by_cases hδ0 : δ = 0
  · have hsqrt0 : Real.sqrt ε ≤ 0 := by
      have hmul : K₀ * Real.sqrt ε ≤ 0 := hδ0 ▸ hKsqrt
      nlinarith
    have hε0 : ε = 0 := by
      have hsq : Real.sqrt ε = 0 := le_antisymm hsqrt0 (Real.sqrt_nonneg ε)
      have := Real.sq_sqrt hε_nn
      rw [hsq, sq, mul_zero] at this
      exact this.symm
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hbool : IsBooleanValued f :=
      isBooleanValued_of_isCloseToBooleanL0_lt_inv_factorial hclose (by rw [hε0]; positivity)
    refine ⟨f, thm_efp hbool hlin, ?_⟩
    simpa [symProb_false] using mul_nonneg hC₀_pos.le (div_nonneg hε_nn hδ_nn)
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hδ0)
  have hε_le_div : ε ≤ ε / δ := (le_div_iff₀ hδ_pos).mpr (by nlinarith)
  have hε_le_ε₀ : ε ≤ ε₀ := by
    have hsqrt_ε₀_pos : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀_pos
    have h1 : (1 / (2 * Real.sqrt ε₀)) * Real.sqrt ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg ε)).trans
        (hKsqrt.trans hδ_half)
    have hsqrt_le : Real.sqrt ε ≤ Real.sqrt ε₀ := by
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.sqrt ε₀ by positivity)
      have hL : 2 * Real.sqrt ε₀ * (1 / (2 * Real.sqrt ε₀) * Real.sqrt ε) = Real.sqrt ε := by
        field_simp [hsqrt_ε₀_pos.ne']
      linarith
    have hsq : Real.sqrt ε ^ 2 ≤ Real.sqrt ε₀ ^ 2 := by
      have hnn := Real.sqrt_nonneg ε
      nlinarith
    rwa [Real.sq_sqrt hε_nn, Real.sq_sqrt hε₀_pos.le] at hsq
  rcases hcore n f ε hlin hclose hf1 hε_le_ε₀ with ⟨H, hH, hfH⟩ | ⟨𝒞, h𝒞, hfh⟩
  · refine ⟨H, hH, ?_⟩
    have hMdiv : M * ε ≤ M * (ε / δ) := mul_le_mul_of_nonneg_left hε_le_div hM_pos.le
    have hKdiv_nn : 0 ≤ 4 * K_cod ^ 2 * (ε / δ) := by positivity
    dsimp [C₀]; linarith
  · have hMε_le : M * ε ≤ δ / 2 := by
      have h2M_le : 2 * M ≤ K₀ ^ 2 := by
        have h1 : Real.sqrt (2 * M) ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
        have hsq : Real.sqrt (2 * M) ^ 2 ≤ K₀ ^ 2 := by
          have hnn := Real.sqrt_nonneg (2 * M)
          nlinarith
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hKsq : K₀ ^ 2 * ε ≤ δ ^ 2 := by
        have h1 : (K₀ * Real.sqrt ε) ^ 2 ≤ δ ^ 2 := by
          have hnn : 0 ≤ K₀ * Real.sqrt ε := by positivity
          nlinarith
        have h2 : (K₀ * Real.sqrt ε) ^ 2 = K₀ ^ 2 * ε := by
          rw [mul_pow, Real.sq_sqrt hε_nn]
        linarith
      have h2Mε : 2 * M * ε ≤ K₀ ^ 2 * ε := mul_le_mul_of_nonneg_right h2M_le hε_nn
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      linarith
    have hsub :
        symProb (fun π ↦ f π = 1) ≤
          symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) + symProb (fun π ↦ f π ≠ cosetSum 𝒞 π) :=
      (symProb_mono fun π hf1π ↦ by
        by_cases h0 : cosetSum 𝒞 π = 0
        · exact Or.inr (by rw [hf1π, h0]; norm_num)
        · exact Or.inl h0).trans (symProb_or_le _ _)
    have hcoset_ge : δ / 2 ≤ symProb (fun π ↦ cosetSum 𝒞 π ≠ 0) := by linarith
    let δ₁ : ℝ := δ / (4 * K_cod)
    have hsqrt_δ₁ : Real.sqrt ε ≤ δ₁ := by
      have hK₀_ge : 4 * K_cod ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : 4 * K_cod * Real.sqrt ε ≤ δ :=
        (mul_le_mul_of_nonneg_right hK₀_ge (Real.sqrt_nonneg ε)).trans hKsqrt
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * K_cod)).mpr h1
    rcases hcod n ε δ₁ 𝒞 h𝒞 hsqrt_δ₁ with ⟨hsmall, _⟩ | ⟨H, hH, hH_err, _⟩
    · have hKδ₁ : K_cod * δ₁ = δ / 4 := by dsimp [δ₁]; field_simp [hK_cod.ne']
      linarith
    · refine ⟨H, hH, ?_⟩
      have htri := symProb_ne_triangle f (cosetSum 𝒞) H
      have hKdiv : K_cod * (ε / δ₁) = 4 * K_cod ^ 2 * (ε / δ) := by
        dsimp [δ₁]; field_simp [hK_cod.ne', hδ_pos.ne']
      have hMdiv : M * ε ≤ M * (ε / δ) := mul_le_mul_of_nonneg_left hε_le_div hM_pos.le
      dsimp [C₀]; linarith

/-- Dictator approximation theorem in $L_0$: there exist universal constants $K, C > 0$ such that
every linear function $f : S_n \to \mathbb{R}$ ($n \ge 1$) that is $\varepsilon$-close to Boolean
in $L_0$ and satisfies $\delta \le \Pr[f = 1] \le 1 - \delta$ with $\delta \ge K \sqrt{\varepsilon}$
is $C (\varepsilon / \delta)$-close in $L_0$ to a permutation dictator. -/
theorem thm_main_3a :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε δ : ℝ),
        IsPermLinear f → IsCloseToBooleanL0 ε f →
        δ ≤ symProb (fun π ↦ f π = 1) → symProb (fun π ↦ f π = 1) ≤ 1 - δ →
        K * Real.sqrt ε ≤ δ →
        ∃ g : Equiv.Perm (Fin n) → ℝ,
          IsPermDictator g ∧
          symProb (fun π ↦ f π ≠ g π) ≤ C * (ε / δ) := by
  obtain ⟨K₀, C₀, hK₀, hC₀, hhalf⟩ := thm_main_3a_le_half
  let K : ℝ := max (2 * K₀) 2
  let C : ℝ := 2 * C₀
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨K, C, hK_pos, hC_pos, fun n _ f ε δ hlin hclose hδ_lo hδ_hi hKsqrt ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hclose.nonneg
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hKsqrt
  have hδ_half : δ ≤ 1 / 2 := by linarith
  by_cases hf1 : symProb (fun π ↦ f π = 1) ≤ 1 / 2
  · have hK₀sqrt : K₀ * Real.sqrt ε ≤ δ := by
      have hK₀_le : K₀ ≤ K := (by linarith : K₀ ≤ 2 * K₀).trans (le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hK₀_le (Real.sqrt_nonneg ε)).trans hKsqrt
    obtain ⟨g, hg, hfg⟩ := hhalf n f ε δ hlin hclose hδ_lo hf1 hK₀sqrt
    have hdiv_nn : 0 ≤ ε / δ := div_nonneg hε_nn hδ_nn
    refine ⟨g, hg, hfg.trans ?_⟩
    dsimp [C]; nlinarith
  · push Not at hf1
    have : Nonempty (Fin n) := ⟨0⟩
    let f' : Equiv.Perm (Fin n) → ℝ := fun π ↦ 1 - f π
    have hf'_eq1 : symProb (fun π ↦ f' π = 1) = symProb (fun π ↦ f π = 0) := by
      congr 1; ext π; dsimp [f']
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hf'_le_half : symProb (fun π ↦ f' π = 1) ≤ 1 / 2 := by
      rw [hf'_eq1]
      have h0_le : symProb (fun π ↦ f π = 0) ≤ symProb (fun π ↦ f π ≠ 1) :=
        symProb_mono fun π h0 ↦ by rw [h0]; norm_num
      have hnot := symProb_not (fun π : Equiv.Perm (Fin n) ↦ f π = 1)
      linarith
    have hε_le_half_δ : ε ≤ δ / 2 := by
      have h2sqrt : 2 * Real.sqrt ε ≤ δ :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg ε)).trans hKsqrt
      have hsq : 4 * ε ≤ δ ^ 2 := by
        have h1 : (2 * Real.sqrt ε) ^ 2 ≤ δ ^ 2 := by
          have hnn : 0 ≤ 2 * Real.sqrt ε := by positivity
          nlinarith
        have h2 : (2 * Real.sqrt ε) ^ 2 = 4 * ε := by
          rw [mul_pow, Real.sq_sqrt hε_nn]; ring
        linarith
      nlinarith
    have hδ'_lo : δ / 2 ≤ symProb (fun π ↦ f' π = 1) := by
      rw [hf'_eq1]
      have hnot := symProb_not (fun π : Equiv.Perm (Fin n) ↦ f π = 1)
      have hcov :
          symProb (fun π ↦ f π ≠ 1) ≤
            symProb (fun π ↦ f π = 0) + symProb (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) :=
        (symProb_mono fun π hne ↦ by
          by_cases h0 : f π = 0
          · exact Or.inl h0
          · exact Or.inr ⟨h0, hne⟩).trans (symProb_or_le _ _)
      have hbad : symProb (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) ≤ ε := isCloseToBooleanL0_iff.mp hclose
      linarith
    have hK₀sqrt' : K₀ * Real.sqrt ε ≤ δ / 2 := by
      have h1 : 2 * K₀ * Real.sqrt ε ≤ δ :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg ε)).trans hKsqrt
      linarith
    obtain ⟨H, hH, hf'H⟩ :=
      hhalf n f' ε (δ / 2) hlin.one_sub hclose.one_sub hδ'_lo hf'_le_half hK₀sqrt'
    refine ⟨fun π ↦ 1 - H π, hH.one_sub, ?_⟩
    rw [symProb_one_sub_ne_eq]
    have heq : C₀ * (ε / (δ / 2)) = C * (ε / δ) := by
      dsimp [C]; rw [div_div_eq_mul_div]; ring
    exact hf'H.trans_eq heq

end MainThreeA

end Papers.arxiv_2107_07833
