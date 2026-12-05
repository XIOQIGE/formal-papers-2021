module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilong Yan, Yuejian Peng, "Non-jumping
   Turán densities of hypergraphs", arXiv:2112.14943, https://arxiv.org/abs/2112.14943, DOI:
   https://doi.org/10.1016/j.disc.2022.113195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14943.IrrationalAsymptotics
public import Papers.arxiv_2112_14943.LimitingHypergraph
public import Papers.arxiv_2112_14943.RationalHost
public import Papers.arxiv_2112_14943.RationalNonJump

import Papers.arxiv_2112_14943.IrrationalSubgraph

/-!
# Irrational Non-Jumping Turán Densities and Uniformity Lifting (`arXiv:2112.14943v1`)

Main irrational non-jump theorem for `3`-uniform hypergraphs (`α_k` is a non-jump for every
`k ≥ 2`), higher-uniformity lifting to `9 * r! / (2 * r ^ r) * α_k` for every `r ≥ 3`, infinitude
of irrational non-jumps for every uniformity `r ≥ 3`, and concrete intended-domain instantiations
for Zilong Yan and Yuejian Peng, *"Non-jumping Turán densities of hypergraphs"*
(`arXiv:2112.14943v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2112_14943.isNonJump_yanPengAlpha`, `not_isJump_yanPengAlpha`.
- `Papers.arxiv_2112_14943.yanPengLiftedAlpha`, `yanPengLiftedAlpha_def`,
  `yanPengLiftedAlpha_three`, `isNonJump_yanPengLiftedAlpha`, `not_isJump_yanPengLiftedAlpha`,
  `irrational_yanPengLiftedAlpha`.
- `Papers.arxiv_2112_14943.infinite_irrational_nonJumps_three`, `infinite_irrational_nonJumps`.
- `Papers.arxiv_2112_14943.yanPengAlpha_two_eq`, `isNonJump_yanPengAlpha_two`,
  `irrational_yanPengAlpha_two`, `card_edges_yanPengSec3Host_one`, `card_edges_yanPengB_four_seven`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.14943v1`):

-  (Section 1, lines 136–138 & Section 4 , lines 377–428):
  `isNonJump_yanPengAlpha`, `not_isJump_yanPengAlpha`.
- Abstract (line 86) & Section 1 irrational non-jump lifting (lines 133, 140):
  `yanPengLiftedAlpha`, `yanPengLiftedAlpha_three`, `isNonJump_yanPengLiftedAlpha`,
  `not_isJump_yanPengLiftedAlpha`, `irrational_yanPengLiftedAlpha`,
  `infinite_irrational_nonJumps_three`, `infinite_irrational_nonJumps`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14943

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Irrational `3`-uniform non-jumps `α_k` (`k ≥ 2`) -/

/-- For every integer `k ≥ 2`, `yanPengAlpha k` is a non-jump for `3`-uniform hypergraphs. -/
theorem isNonJump_yanPengAlpha {k : ℕ} (hk : 2 ≤ k) : IsNonJump 3 (yanPengAlpha k) := by
  have hk1 : 1 ≤ k := by omega
  refine isNonJump_of_host_construction (by norm_num) (yanPengAlpha_pos hk1).le
    (yanPengAlpha_lt_one hk1) ?_
  intro s hs
  rcases exists_yanPengSec4AlteredHost_lagrangian_ge hk hs with ⟨c₁, hc₁, T₀, hT₀_ge, hT₀⟩
  rcases hT₀ T₀ (le_refl T₀) with ⟨A, hA_sparse, hA_lag⟩
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  refine ⟨Fin T₀, inferInstance, inferInstance, ⟨⟨0, by omega⟩⟩,
    yanPengSec4AlteredHost k T₀ A, c₁ / (T₀ : ℝ), div_pos hc₁ hT₀_pos, ?_, ?_⟩
  · rwa [hfac]
  · intro m hm M hemb
    rw [hfac]
    exact lagrangian_le_yanPengAlpha_div_six_of_embeds_yanPengSec4AlteredHost hk hA_sparse
      (by simpa using hm) hemb

/-- Negated-jump formulation of `isNonJump_yanPengAlpha`: for every `k ≥ 2`, `yanPengAlpha k` is
not a jump for `r = 3`. -/
theorem not_isJump_yanPengAlpha {k : ℕ} (hk : 2 ≤ k) : ¬ IsJump 3 (yanPengAlpha k) :=
  (isNonJump_yanPengAlpha hk).not_isJump

/-! ### 2. Higher-uniformity lifting and infinitude of irrational non-jumps -/

/-- Lifted irrational density family `9 * r! / (2 * r ^ r) * α_k` for uniformity `r`. -/
noncomputable def yanPengLiftedAlpha (r k : ℕ) : ℝ :=
  9 * (r.factorial : ℝ) / (2 * (r : ℝ) ^ r) * yanPengAlpha k

/-- Unapplied structural equation for `yanPengLiftedAlpha`. -/
theorem yanPengLiftedAlpha_def (r k : ℕ) :
    yanPengLiftedAlpha r k = 9 * (r.factorial : ℝ) / (2 * (r : ℝ) ^ r) * yanPengAlpha k := by rfl

/-- At `r = 3`, `yanPengLiftedAlpha 3 k` coincides with `yanPengAlpha k`. -/
@[simp] theorem yanPengLiftedAlpha_three (k : ℕ) :
    yanPengLiftedAlpha 3 k = yanPengAlpha k := by
  rw [yanPengLiftedAlpha_def]
  norm_num

/-- For every uniformity `r ≥ 3` and `k ≥ 2`, `yanPengLiftedAlpha r k` is a non-jump for `r`. -/
theorem isNonJump_yanPengLiftedAlpha {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    IsNonJump r (yanPengLiftedAlpha r k) := by
  have h3 : IsNonJump 3 ((9 / 2 * yanPengAlpha k) * ((3 : ℕ).factorial : ℝ) / (3 : ℝ) ^ 3) := by
    convert isNonJump_yanPengAlpha hk using 1
    norm_num
    ring
  convert isNonJump_mul_factorial_div_pow (le_refl 3) hr h3 using 1
  rw [yanPengLiftedAlpha_def]
  ring

/-- Negated-jump formulation of `isNonJump_yanPengLiftedAlpha`: for `r ≥ 3` and `k ≥ 2`,
`yanPengLiftedAlpha r k` is not a jump for `r`. -/
theorem not_isJump_yanPengLiftedAlpha {r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) :
    ¬ IsJump r (yanPengLiftedAlpha r k) :=
  (isNonJump_yanPengLiftedAlpha hr hk).not_isJump

/-- For every `r ≥ 1` and `k ≥ 1`, `yanPengLiftedAlpha r k` is irrational. -/
theorem irrational_yanPengLiftedAlpha {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    Irrational (yanPengLiftedAlpha r k) := by
  let q : ℚ := 9 * (r.factorial : ℚ) / (2 * (r : ℚ) ^ r)
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℚ) < (r.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hq : q ≠ 0 := ne_of_gt (by dsimp [q]; positivity)
  have heq : yanPengLiftedAlpha r k = (q : ℝ) * yanPengAlpha k := by
    rw [yanPengLiftedAlpha_def]
    dsimp [q]
    push_cast
    rfl
  rw [heq]
  exact (irrational_yanPengAlpha hk).ratCast_mul hq

/-- There exist infinitely many irrational non-jumping Turán densities for `r = 3`. -/
theorem infinite_irrational_nonJumps_three :
    {α : ℝ | IsNonJump 3 α ∧ Irrational α}.Infinite := by
  have hsub : ((fun k : ℕ ↦ (1 : ℝ) * yanPengAlpha k) '' Set.Ici 2) ⊆
      {α : ℝ | IsNonJump 3 α ∧ Irrational α} := by
    rintro _ ⟨k, hk, rfl⟩
    dsimp only
    rw [one_mul]
    have hk2 : 2 ≤ k := Set.mem_Ici.mp hk
    exact ⟨isNonJump_yanPengAlpha hk2, irrational_yanPengAlpha (by omega)⟩
  exact (infinite_image_mul_yanPengAlpha one_ne_zero).mono hsub

/-- For every uniformity `r ≥ 3`, there exist infinitely many irrational non-jumping densities. -/
theorem infinite_irrational_nonJumps {r : ℕ} (hr : 3 ≤ r) :
    {α : ℝ | IsNonJump r α ∧ Irrational α}.Infinite := by
  let c : ℝ := 9 * (r.factorial : ℝ) / (2 * (r : ℝ) ^ r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hc : c ≠ 0 := ne_of_gt (by dsimp [c]; positivity)
  have hsub : ((fun k : ℕ ↦ c * yanPengAlpha k) '' Set.Ici 2) ⊆
      {α : ℝ | IsNonJump r α ∧ Irrational α} := by
    rintro _ ⟨k, hk, rfl⟩
    have hk2 : 2 ≤ k := Set.mem_Ici.mp hk
    change IsNonJump r (yanPengLiftedAlpha r k) ∧ Irrational (yanPengLiftedAlpha r k)
    exact ⟨isNonJump_yanPengLiftedAlpha hr hk2, irrational_yanPengLiftedAlpha (by omega) (by omega)⟩
  exact (infinite_image_mul_yanPengAlpha hc).mono hsub

/-! ### 3. Concrete intended-domain evaluations -/

/-- Explicit evaluation `α_2 = (20 + 14 * √7) / 81` at the base index `k = 2`. -/
theorem yanPengAlpha_two_eq :
    yanPengAlpha 2 = (20 + 14 * Real.sqrt 7) / 81 := by
  rw [yanPengAlpha_def]
  norm_num
  ring

/-- The concrete irrational density `(20 + 14 * √7) / 81` is a `3`-uniform non-jump. -/
theorem isNonJump_yanPengAlpha_two :
    IsNonJump 3 ((20 + 14 * Real.sqrt 7) / 81) :=
  yanPengAlpha_two_eq ▸ isNonJump_yanPengAlpha (le_refl 2)

/-- The concrete `3`-uniform non-jump `(20 + 14 * √7) / 81` is irrational. -/
theorem irrational_yanPengAlpha_two :
    Irrational ((20 + 14 * Real.sqrt 7) / 81) :=
  yanPengAlpha_two_eq ▸ irrational_yanPengAlpha (by norm_num : 1 ≤ 2)

/-- Concrete hyperedge count `#(yanPengSec3Host 1).edges = 7` on `Fin 5`. -/
theorem card_edges_yanPengSec3Host_one : #(yanPengSec3Host 1).edges = 7 := by
  rw [card_edges_yanPengSec3Host]
  norm_num

/-- Concrete hyperedge count `#(yanPengB 4 7).edges = 34` on `Fin 7` (all `35` triples except
`{4, 5, 6}`). -/
theorem card_edges_yanPengB_four_seven : #(yanPengB 4 7).edges = 34 := by
  rw [yanPengB_def]
  decide

end Papers.arxiv_2112_14943
