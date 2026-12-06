module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EDUARDO SILVA, "Subshifts and colorings on
   ascending HNN-extensions of finitely generated abelian groups", arXiv:2103.04414v3,
   https://arxiv.org/abs/2103.04414, DOI: https://doi.org/10.1017/etds.2021.95. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04414.EntropyBounds

import Mathlib.Topology.Order

/-!
# Three-Color Topological Entropy Positivity and Summary Bounds on $\mathrm{BS}(1, N)$

This module formalizes the `3`-color topological entropy lower bounds, strict positivity, and
summary entropy theorem for `gcsSubshift N n` on $\mathrm{BS}(1, N)$ (`2 ≤ N`) from Eduardo Silva,
*Subshifts and colorings on ascending HNN-extensions of finitely generated abelian groups*
(`arXiv:2103.04414v3`), under standard Lean axioms:

1. **Odd `N`**: `(log 2) / 2 ≤ (gcsSubshift N 3).topEntropy`
   (`half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd`).
2. **Even `N`, strict positivity, and summary**:
   `log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even`,
   `log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even`,
   `pos_topologicalEntropy_gcsSubshift_three`, and `summary_gcs_entropy`.

## Main declarations

* `Papers.arxiv_2103_04414.half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd`
* `Papers.arxiv_2103_04414.log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even`,
  `Papers.arxiv_2103_04414.log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even`,
  `Papers.arxiv_2103_04414.pos_topologicalEntropy_gcsSubshift_three`,
  `Papers.arxiv_2103_04414.summary_gcs_entropy`

## Source correspondence

* `Subshifts_and_colorings_on_ascending_HNN_extensions.tex` (`arXiv:2103.04414v3`):
  - Theorem 1.3: `summary_gcs_entropy`.
  - Theorem 4.11:
    `half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd`,
    `log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even`,
    `log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even`,
    `pos_topologicalEntropy_gcsSubshift_three`.
-/

public section

namespace Papers.arxiv_2103_04414

open BaumslagSolitar Filter Set SymbolicDynamics.FullShift
open scoped Topology

private noncomputable def bsNatCoords (N : ℕ) (g : BaumslagSolitar 1 (N : ℤ)) : ℕ × ℕ := by
  classical
  exact if h : ∃ p : ℕ × ℕ, g = (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2
    then h.choose else (0, 0)

private lemma bsNatCoords_apply {N : ℕ} (hN : 1 ≤ N) (k i : ℕ) :
    bsNatCoords N ((a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i) = (k, i) := by
  classical
  have hex : ∃ p : ℕ × ℕ, (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i =
      (a 1 (N : ℤ)) ^ (p.1 : ℤ) * (t 1 (N : ℤ)) ^ p.2 := ⟨(k, i), rfl⟩
  simp only [bsNatCoords, hex, ↓reduceDIte]
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
    (a₁ := ((hex.choose.1 : ℤ), hex.choose.2)) (a₂ := ((k : ℤ), i)) hex.choose_spec.symm
  simp only [Prod.mk.injEq, Nat.cast_inj] at hinj; exact Prod.ext hinj.1 hinj.2

private lemma a_pow_mul_t_pow_mem_bsRectangle_iff {N m k i : ℕ} (hN : 1 ≤ N) :
    (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ i ∈ bsRectangle N m ↔ k < N ^ m ∧ i < m := by
  rw [mem_bsRectangle_iff]
  refine ⟨fun ⟨k', hk', i', hi', heq⟩ ↦ ?_, fun ⟨hk, hi⟩ ↦ ⟨k, hk, i, hi, rfl⟩⟩
  have hinj := bs_a_zpow_mul_t_pow_injective (N := N) (by omega)
    (a₁ := ((k : ℤ), i)) (a₂ := ((k' : ℤ), i')) heq
  simp only [Prod.mk.injEq, Nat.cast_inj] at hinj; exact ⟨hinj.1 ▸ hk', hinj.2 ▸ hi'⟩

section ThreeColorsPositiveEntropy

private lemma two_pow_le_patternCard_of_zero_neighbors {N m : ℕ} (hN : 2 ≤ N)
    (p₀ : bsRectangle N m → Fin 3) (hp₀ : IsLocallyAdmissibleGCS N 3 (bsRectangle N m) p₀)
    (I : Finset (BaumslagSolitar 1 (N : ℤ))) (hIR : I ⊆ bsRectangle N m)
    (hI_nz : ∀ (u : BaumslagSolitar 1 (N : ℤ)) (huI : u ∈ I), p₀ ⟨u, hIR huI⟩ ≠ 0)
    (hI_nb : ∀ u ∈ I, ∀ v : bsRectangle N m, (bsCayley N).Adj u v.1 → p₀ v = 0) :
    2 ^ I.card ≤
      Nat.card (admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3))
        (bsRectangle N m)) := by
  classical
  let R := bsRectangle N m
  let mkPat (f : I → Fin 2) : R → Fin 3 :=
    fun u ↦ if hu : u.1 ∈ I then ⟨(f ⟨u.1, hu⟩).val + 1, by omega⟩ else p₀ u
  have hloc : ∀ f : I → Fin 2, IsLocallyAdmissibleGCS N 3 R (mkPat f) := fun f ↦ by
    rw [isLocallyAdmissibleGCS_iff]; intro u v huv; dsimp only [mkPat]
    by_cases hu : u.1 ∈ I <;> by_cases hv : v.1 ∈ I
    · exact (hI_nz v.1 hv (hI_nb u.1 hu v huv)).elim
    · rw [dite_eq_left hu, dite_eq_right hv, hI_nb u.1 hu v huv]
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    · rw [dite_eq_right hu, dite_eq_left hv, hI_nb v.1 hv u huv.symm]
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    · rw [dite_eq_right hu, dite_eq_right hv]; exact (isLocallyAdmissibleGCS_iff N 3).mp hp₀ u v huv
  let emb : (I → Fin 2) →
      admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3)) R :=
    fun f ↦ ⟨mkPat f, globallyAdmissible_bsRectangle_of_three_le hN (by decide) m (hloc f)⟩
  have hemb_inj : Function.Injective emb := fun f₁ f₂ h ↦ funext fun a ↦ by
    have heval : mkPat f₁ ⟨a.1, hIR a.2⟩ = mkPat f₂ ⟨a.1, hIR a.2⟩ :=
      congrFun (congrArg Subtype.val h) ⟨a.1, hIR a.2⟩
    dsimp only [mkPat] at heval; rw [dite_eq_left a.2, dite_eq_left a.2] at heval
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val heval))
  rw [← show Nat.card (I → Fin 2) = 2 ^ I.card by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_coe]]
  exact Nat.card_le_card_of_injective emb hemb_inj

private lemma fin_two_eq_of_ne_of_ne {x y b : Fin 2} (hx : x ≠ b) (hy : y ≠ b) : x = y := by
  fin_cases x <;> fin_cases y <;> fin_cases b <;> simp_all

/-- For odd `N ≥ 2`, bipartiteness of `bsCayley N` yields at least `2 ^ ⌈|R_m| / 2⌉` admissible
`3`-colorings on each rectangle, giving
`(Real.log 2) / 2 ≤ (gcsSubshift N 3).topEntropy`. -/
theorem half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd {N : ℕ} (hN : 2 ≤ N)
    (hodd : Odd N) : Real.log 2 / 2 ≤ (gcsSubshift N 3).topEntropy := by
  classical
  have hN1 : 1 ≤ N := by omega
  let c₀ := oddTwoColoring hodd 0
  have hc₀_adj := (mem_gcsSubshift_iff_forall_adj hN1 2).mp (oddTwoColoring_mem hodd 0)
  refine ge_of_tendsto
    ((gcsSubshift N 3).tendsto_topEntropy_of_isRightFoelnerSeq (bsRectangle_isRightFoelnerSeq hN))
    (Filter.Eventually.of_forall fun m ↦ ?_)
  let R := bsRectangle N (m + 1)
  let R₀ := R.filter fun u ↦ c₀ u = 0
  let R₁ := R.filter fun u ↦ c₀ u = 1
  have hR₁_eq : R₁ = R.filter fun u ↦ ¬ c₀ u = 0 := Finset.filter_congr fun u _ ↦ by
    generalize c₀ u = x; fin_cases x <;> decide
  have hsum : R₀.card + R₁.card = R.card :=
    hR₁_eq ▸ Finset.card_filter_add_card_filter_not (s := R) (fun u ↦ c₀ u = 0)
  let A := if R₀.card ≤ R₁.card then R₁ else R₀
  let b : Fin 2 := if R₀.card ≤ R₁.card then 1 else 0
  have hcard_A : R.card ≤ 2 * A.card := by dsimp only [A]; split_ifs <;> omega
  have hA_sub : A ⊆ R := by dsimp only [A]; split_ifs <;> exact Finset.filter_subset _ R
  have hmem_A : ∀ u ∈ R, u ∈ A ↔ c₀ u = b := fun u huR ↦ by
    dsimp only [A, b]; split_ifs <;> simp [R₀, R₁, huR]
  let p₀ : R → Fin 3 := fun u ↦ if c₀ u.1 = b then 1 else 0
  have hp₀ : IsLocallyAdmissibleGCS N 3 R p₀ := by
    rw [isLocallyAdmissibleGCS_iff]; intro u v huv
    have hne := hc₀_adj u.1 v.1 huv; dsimp only [p₀]
    by_cases hu : c₀ u.1 = b <;> by_cases hv : c₀ v.1 = b
    · exact (hne (hu.trans hv.symm)).elim
    · rw [ite_eq_left hu, ite_eq_right hv]; decide
    · rw [ite_eq_right hu, ite_eq_left hv]; decide
    · exact (hne (fin_two_eq_of_ne_of_ne hu hv)).elim
  have hpat_ge := two_pow_le_patternCard_of_zero_neighbors hN p₀ hp₀ A hA_sub
    (fun u huA ↦ by simp [p₀, (hmem_A u (hA_sub huA)).mp huA])
    (fun u huA v huv ↦ by
      have : c₀ v.1 ≠ b := fun hvb ↦
        hc₀_adj u v.1 huv (((hmem_A u (hA_sub huA)).mp huA).trans hvb.symm)
      simp [p₀, this])
  have hR_pos : (0 : ℝ) < (R.card : ℝ) :=
    Nat.cast_pos.mpr (bsRectangle_nonempty hN1 (Nat.succ_pos m)).card_pos
  have hlog := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ A.card) ≤
    (Nat.card (admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3))
      R) : ℝ) by exact_mod_cast hpat_ge)
  rw [Real.log_pow] at hlog
  have hcard_A_R : (R.card : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hcard_A
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hR_pos]
  calc (Real.log 2 / 2) * (R.card : ℝ) ≤ (Real.log 2 / 2) * (2 * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_A_R (by positivity)
    _ = (A.card : ℝ) * Real.log 2 := by ring
    _ ≤ Real.log (Nat.card (admissibleBlocks
          (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3)) R) : ℝ) := hlog

/-- The literal periodic `3`-coloring pattern on `bsRectangle 2 (2 * m)` corresponding to the
displayed even-`N` formula at `N = 2`: `[0, 1, 2, 1, 2]` mod `5` on even levels and
`[α, 1, 0, 0, 2]` mod `5` on odd levels. -/
noncomputable def evenLiteralPatternBsTwo (m : ℕ) (α : Fin 3)
    (u : bsRectangle 2 (2 * m)) : Fin 3 := by
  classical
  exact if h : ∃ p : ℕ × ℕ, u.1 = (a 1 (2 : ℤ)) ^ (p.1 : ℤ) * (t 1 (2 : ℤ)) ^ p.2 then
    if h.choose.2 % 2 = 0 then
      if h.choose.1 % 5 = 0 then 0 else if h.choose.1 % 5 = 2 ∨ h.choose.1 % 5 = 4 then 2 else 1
    else if h.choose.1 % 5 = 0 then α else if h.choose.1 % 5 = 2 ∨ h.choose.1 % 5 = 3 then 0
      else if h.choose.1 % 5 = 4 then 2 else 1
  else 0

/-- Definitional expansion of `evenLiteralPatternBsTwo`. -/
theorem evenLiteralPatternBsTwo_def (m : ℕ) (α : Fin 3) :
    evenLiteralPatternBsTwo m α = fun u ↦ by
      classical
      exact if h : ∃ p : ℕ × ℕ, u.1 = (a 1 (2 : ℤ)) ^ (p.1 : ℤ) * (t 1 (2 : ℤ)) ^ p.2 then
        if h.choose.2 % 2 = 0 then
          if h.choose.1 % 5 = 0 then 0 else if h.choose.1 % 5 = 2 ∨ h.choose.1 % 5 = 4 then 2
          else 1
        else if h.choose.1 % 5 = 0 then α else if h.choose.1 % 5 = 2 ∨ h.choose.1 % 5 = 3 then 0
          else if h.choose.1 % 5 = 4 then 2 else 1
      else 0 := by rfl

@[simp, grind =]
theorem evenLiteralPatternBsTwo_apply (m : ℕ) (α : Fin 3) (k i : ℕ)
    (hmem : (a 1 2) ^ k * (t 1 2) ^ i ∈ bsRectangle 2 (2 * m)) :
    evenLiteralPatternBsTwo m α ⟨(a 1 2) ^ k * (t 1 2) ^ i, hmem⟩ =
      if i % 2 = 0 then
        if k % 5 = 0 then 0 else if k % 5 = 2 ∨ k % 5 = 4 then 2 else 1
      else if k % 5 = 0 then α else if k % 5 = 2 ∨ k % 5 = 3 then 0
        else if k % 5 = 4 then 2 else 1 := by
  classical
  have hex : ∃ p : ℕ × ℕ, (a 1 2) ^ k * (t 1 2) ^ i =
      (a 1 (2 : ℤ)) ^ (p.1 : ℤ) * (t 1 (2 : ℤ)) ^ p.2 := ⟨(k, i), by simp [zpow_natCast]⟩
  have hinj := bs_a_zpow_mul_t_pow_injective (N := 2) (by decide)
    (a₁ := ((hex.choose.1 : ℤ), hex.choose.2)) (a₂ := ((k : ℤ), i))
    (hex.choose_spec.symm.trans (by simp [zpow_natCast]))
  simp only [Prod.mk.injEq, Nat.cast_inj] at hinj
  simp only [evenLiteralPatternBsTwo, Nat.cast_ofNat, hex, ↓reduceDIte, hinj.1, hinj.2]

/-- General counterexample on `bsRectangle 2 (2 * m)` (`1 ≤ m`): no pattern `p` assigning color `1`
to both `a` (even-level index `k = 1`, under either period `2N + 1 = 5` or `4N + 1 = 9`) and `a * t`
(odd-level block `i = 0, j = 0, k = 1`) is locally admissible for `gcsSubshift 2 3`. -/
theorem not_isLocallyAdmissible_of_even_display_eqs_bs_two {m : ℕ} (hm : 1 ≤ m)
    (p : bsRectangle 2 (2 * m) → Fin 3)
    (ha : ∀ hmem : a 1 2 ∈ bsRectangle 2 (2 * m), p ⟨a 1 2, hmem⟩ = 1)
    (hat : ∀ hmem : a 1 2 * t 1 2 ∈ bsRectangle 2 (2 * m), p ⟨a 1 2 * t 1 2, hmem⟩ = 1) :
    ¬ IsLocallyAdmissibleGCS 2 3 (bsRectangle 2 (2 * m)) p := fun hadm ↦ by
  have hk : 1 < 2 ^ (2 * m) := one_lt_pow₀ (by decide) (by omega)
  have hu : a 1 2 ∈ bsRectangle 2 (2 * m) := by
    simpa using (a_pow_mul_t_pow_mem_bsRectangle_iff (N := 2) (k := 1) (i := 0) (by decide)).mpr
      ⟨hk, by omega⟩
  have hv : a 1 2 * t 1 2 ∈ bsRectangle 2 (2 * m) := by
    simpa using (a_pow_mul_t_pow_mem_bsRectangle_iff (N := 2) (k := 1) (i := 1) (by decide)).mpr
      ⟨hk, by omega⟩
  have hadj : (bsCayley 2).Adj (a 1 2) (a 1 2 * t 1 2) :=
    (bsCayley_adj_iff_signed (N := 2) (by decide) _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact (isLocallyAdmissibleGCS_iff 2 3).mp hadm ⟨_, hu⟩ ⟨_, hv⟩ hadj ((ha hu).trans (hat hv).symm)

/-- Counterexample showing that for every `1 ≤ m` and `α : Fin 3`, `evenLiteralPatternBsTwo m α` is
not locally admissible on `bsRectangle 2 (2 * m)` (vertical color-`1` clash at `k = 1`). -/
theorem not_isLocallyAdmissible_even_literal_formula_bs_two {m : ℕ} (hm : 1 ≤ m) (α : Fin 3) :
    ¬ IsLocallyAdmissibleGCS 2 3 (bsRectangle 2 (2 * m)) (evenLiteralPatternBsTwo m α) :=
  not_isLocallyAdmissible_of_even_display_eqs_bs_two hm (evenLiteralPatternBsTwo m α)
    (fun hmem ↦ by
      simpa using evenLiteralPatternBsTwo_apply m α 1 0 (by simpa using hmem))
    (fun hmem ↦ by
      simpa using evenLiteralPatternBsTwo_apply m α 1 1 (by simpa using hmem))

/-- In `bsRectangle 2 (2 * m)` for `2 ≤ m` (where `⌊2^(2m) / 5⌋ ≥ 3 ≥ 1`), the literal pattern
`evenLiteralPatternBsTwo m α` also assigns color `2` to both endpoints of the vertical edge between
`a^4` and `a^4 * t` (`k = 4`). -/
theorem evenLiteralPatternBsTwo_clash_at_four {m : ℕ} (hm : 2 ≤ m) (α : Fin 3) :
    ∃ u v : bsRectangle 2 (2 * m),
      u.1 = (a 1 2) ^ 4 ∧ v.1 = (a 1 2) ^ 4 * t 1 2 ∧
        (bsCayley 2).Adj u.1 v.1 ∧
        evenLiteralPatternBsTwo m α u = 2 ∧ evenLiteralPatternBsTwo m α v = 2 := by
  have hk : 4 < 2 ^ (2 * m) := lt_of_lt_of_le (by decide : 4 < 2 ^ 4)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : (a 1 2) ^ 4 * (t 1 2) ^ 0 ∈ bsRectangle 2 (2 * m) := by
    simpa using (a_pow_mul_t_pow_mem_bsRectangle_iff (N := 2) (k := 4) (i := 0) (by decide)).mpr
      ⟨hk, by omega⟩
  have hv : (a 1 2) ^ 4 * (t 1 2) ^ 1 ∈ bsRectangle 2 (2 * m) := by
    simpa using (a_pow_mul_t_pow_mem_bsRectangle_iff (N := 2) (k := 4) (i := 1) (by decide)).mpr
      ⟨hk, by omega⟩
  refine ⟨⟨_, hu⟩, ⟨_, hv⟩, by simp, by simp,
    (bsCayley_adj_iff_signed (N := 2) (by decide) _ _).mpr (Or.inr (Or.inr (Or.inl (by simp)))),
    ?_, ?_⟩ <;> (rw [evenLiteralPatternBsTwo_apply]; rfl)

private lemma a_natCast_mul_t_pow_inj {N k₁ y₁ k₂ y₂ : ℕ} (hN : 1 ≤ N)
    (h : (a 1 (N : ℤ)) ^ (k₁ : ℤ) * (t 1 (N : ℤ)) ^ y₁ =
      (a 1 (N : ℤ)) ^ (k₂ : ℤ) * (t 1 (N : ℤ)) ^ y₂) : k₁ = k₂ ∧ y₁ = y₂ :=
  Prod.mk.inj <|
    (bsNatCoords_apply hN k₁ y₁).symm.trans ((congrArg (bsNatCoords N) h).trans
      (bsNatCoords_apply hN k₂ y₂))

private lemma two_pow_div_mul_le_patternCard_of_periodic {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (colE colO : ℕ → Fin 3)
    (hvert : ∀ r < M, colE r ≠ colO r)
    (heven_step : ∀ j r : ℕ, r < M → colE r ≠ colE ((r + N ^ (2 * j)) % M))
    (hodd_step : ∀ j r : ℕ, r < M → colO r ≠ colO ((r + N ^ (2 * j + 1)) % M))
    (hO0 : colO 0 ≠ 0) (hE0 : colE 0 = 0)
    (hO_fwd : ∀ j : ℕ, colO (N ^ (2 * j + 1) % M) = 0)
    (hO_bwd : ∀ j r : ℕ, r < M → (r + N ^ (2 * j + 1)) % M = 0 → colO r = 0)
    (m : ℕ) :
    2 ^ ((N ^ (2 * m) / M) * m) ≤
      Nat.card (admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3))
        (bsRectangle N (2 * m))) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hM0 : 0 < M := by omega
  let R := bsRectangle N (2 * m)
  let p₀ (u : R) : Fin 3 :=
    if (bsNatCoords N u.1).2 % 2 = 0 then colE ((bsNatCoords N u.1).1 % M)
    else colO ((bsNatCoords N u.1).1 % M)
  have hp₀ : IsLocallyAdmissibleGCS N 3 R p₀ := by
    rw [isLocallyAdmissibleGCS_iff_gens hN1 3]
    intro u hu s hs hus
    rcases (mem_bsRectangle_iff N (2 * m)).mp hu with ⟨k, _, y, _, rfl⟩
    have hr : k % M < M := Nat.mod_lt k hM0
    rcases (mem_bsGenSet_iff N).mp hs with rfl | rfl
    · have hua : (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ y * a 1 (N : ℤ) =
          (a 1 (N : ℤ)) ^ ((k + N ^ y : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ y := by
        rw [bs_a_zpow_mul_t_pow_mul_a, Nat.cast_add, Nat.cast_pow]
      dsimp only [p₀]
      simp only [hua, bsNatCoords_apply hN1 k y, bsNatCoords_apply hN1 (k + N ^ y) y]
      rw [(Nat.mod_add_mod k M (N ^ y)).symm]
      by_cases hy : y % 2 = 0
      · rw [ite_eq_left hy, ite_eq_left hy, show y = 2 * (y / 2) by omega]
        exact heven_step (y / 2) (k % M) hr
      · rw [ite_eq_right hy, ite_eq_right hy, show y = 2 * (y / 2) + 1 by omega]
        exact hodd_step (y / 2) (k % M) hr
    · have hut : (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ y * t 1 (N : ℤ) =
          (a 1 (N : ℤ)) ^ (k : ℤ) * (t 1 (N : ℤ)) ^ (y + 1) := by rw [mul_assoc, ← pow_succ]
      dsimp only [p₀]
      simp only [hut, bsNatCoords_apply hN1 k y, bsNatCoords_apply hN1 k (y + 1)]
      by_cases hy : y % 2 = 0
      · have hy1 : (y + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left hy, ite_eq_right hy1]; exact hvert (k % M) hr
      · have hy1 : (y + 1) % 2 = 0 := by omega
        rw [ite_eq_right hy, ite_eq_left hy1]; exact (hvert (k % M) hr).symm
  let fn (q : ℕ × ℕ) : BaumslagSolitar 1 (N : ℤ) :=
    (a 1 (N : ℤ)) ^ ((M * q.1 : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ (2 * q.2 + 1)
  let I := (Finset.range (N ^ (2 * m) / M) ×ˢ Finset.range m).image fn
  have hfn_inj : Function.Injective fn := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    rcases a_natCast_mul_t_pow_inj hN1 h with ⟨h1, h2⟩
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hM0 h1) (by omega)
  have hI_card : I.card = (N ^ (2 * m) / M) * m := by
    rw [Finset.card_image_of_injective _ hfn_inj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have hIR : I ⊆ R := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨⟨i, j⟩, hij, rfl⟩
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    exact (a_pow_mul_t_pow_mem_bsRectangle_iff hN1).mpr
      ⟨(Nat.mul_lt_mul_of_pos_left hi hM0).trans_le (Nat.mul_div_le _ M), by omega⟩
  rw [← hI_card]
  refine two_pow_le_patternCard_of_zero_neighbors hN p₀ hp₀ I hIR
    (fun u huI ↦ ?_) (fun u huI v huv ↦ ?_)
  · rcases Finset.mem_image.mp huI with ⟨⟨i, j⟩, _, rfl⟩
    dsimp only [p₀, fn]
    rw [bsNatCoords_apply hN1 (M * i) (2 * j + 1), ite_eq_right (by omega), Nat.mul_mod_right]
    exact hO0
  · rcases Finset.mem_image.mp huI with ⟨⟨i, j⟩, _, rfl⟩
    rcases (mem_bsRectangle_iff N (2 * m)).mp v.2 with ⟨kv, _, yv, _, hv_eq⟩
    have hv_sub : v = ⟨(a 1 (N : ℤ)) ^ (kv : ℤ) * (t 1 (N : ℤ)) ^ yv, hv_eq ▸ v.2⟩ :=
      Subtype.ext hv_eq
    rw [hv_sub]; dsimp only [p₀]
    rw [bsNatCoords_apply hN1 kv yv]
    rw [hv_eq] at huv
    rcases (bsCayley_adj_iff_signed hN1 _ _).mp huv with h | h | h | h
    · dsimp only [fn] at h
      rw [bs_a_zpow_mul_t_pow_mul_a, ← Nat.cast_pow, ← Nat.cast_add] at h
      rcases a_natCast_mul_t_pow_inj hN1 h with ⟨rfl, rfl⟩
      rw [ite_eq_right (by omega), Nat.mul_add_mod, hO_fwd j]
    · have h' : fn (i, j) =
          (a 1 (N : ℤ)) ^ ((kv + N ^ yv : ℕ) : ℤ) * (t 1 (N : ℤ)) ^ yv := by
        have hmul := congrArg (· * a 1 (N : ℤ)) h.symm
        rw [mul_assoc, inv_mul_cancel, mul_one, bs_a_zpow_mul_t_pow_mul_a, ← Nat.cast_pow,
          ← Nat.cast_add] at hmul
        exact hmul
      rcases a_natCast_mul_t_pow_inj hN1 h' with ⟨hk_eq, rfl⟩
      dsimp only at hk_eq ⊢
      rw [ite_eq_right (by omega)]
      refine hO_bwd j (kv % M) (Nat.mod_lt kv hM0) ?_
      rw [Nat.mod_add_mod, ← hk_eq, Nat.mul_mod_right]
    · dsimp only [fn] at h; rw [mul_assoc, ← pow_succ] at h
      rcases a_natCast_mul_t_pow_inj hN1 h with ⟨rfl, rfl⟩
      rw [ite_eq_left (by omega), Nat.mul_mod_right, hE0]
    · have h' : fn (i, j) = (a 1 (N : ℤ)) ^ (kv : ℤ) * (t 1 (N : ℤ)) ^ (yv + 1) := by
        have hmul := congrArg (· * t 1 (N : ℤ)) h.symm
        simpa [mul_assoc, ← pow_succ] using hmul
      rcases a_natCast_mul_t_pow_inj hN1 h' with ⟨rfl, _⟩
      rw [ite_eq_left (by omega), Nat.mul_mod_right, hE0]

private lemma log_two_div_two_mul_le_of_pow_le {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (hpat : ∀ m : ℕ, 1 ≤ m → 2 ^ ((N ^ (2 * m) / M) * m) ≤
      Nat.card (admissibleBlocks (gcsSubshift N 3 : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3))
        (bsRectangle N (2 * m)))) :
    Real.log 2 / (2 * (M : ℝ)) ≤ (gcsSubshift N 3).topEntropy := by
  let X := gcsSubshift N 3
  have hN1 : 1 ≤ N := by omega
  have hφ : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hsub :=
    (X.tendsto_topEntropy_of_isRightFoelnerSeq (bsRectangle_isRightFoelnerSeq hN)).comp hφ
  let bSeq (n : ℕ) : ℝ := Real.log 2 / (2 * (M : ℝ)) - (Real.log 2 / 2) / ((n + 1 : ℕ) : ℝ)
  have hb : Tendsto bSeq atTop (𝓝 (Real.log 2 / (2 * (M : ℝ)))) := by
    have h0 : Tendsto (fun n : ℕ ↦ (Real.log 2 / 2) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 / 2)).comp (tendsto_add_atTop_nat 1)
    simpa [bSeq] using (tendsto_const_nhds (x := Real.log 2 / (2 * (M : ℝ)))).sub h0
  refine le_of_tendsto_of_tendsto hb hsub (Filter.Eventually.of_forall fun n ↦ ?_)
  let m := n + 1
  have hm : 1 ≤ m := Nat.succ_pos n
  have hrect_eq : bsRectangle N (2 * n + 1 + 1) = bsRectangle N (2 * m) :=
    congrArg (bsRectangle N) (by omega)
  change bSeq n ≤ Real.log (Nat.card (admissibleBlocks
      (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3)) (bsRectangle N (2 * n + 1 + 1))) : ℝ) /
    ((bsRectangle N (2 * n + 1 + 1)).card : ℝ)
  rw [hrect_eq]
  let P := N ^ (2 * m)
  let Q := P / M
  have hP_ge_m : m ≤ P := (Nat.le_of_lt Nat.lt_two_pow_self).trans <|
    (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 2 * m)).trans (Nat.pow_le_pow_left hN _)
  have hdiv_nat : P ≤ (Q + 1) * M := by
    dsimp only [Q]
    have h1 := Nat.div_add_mod P M
    have h2 := Nat.mod_lt P (show 0 < M by omega)
    nlinarith
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hPR_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le hmR_pos (by exact_mod_cast hP_ge_m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ_ge : (P : ℝ) / (M : ℝ) - 1 ≤ (Q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hMR_pos]
    exact_mod_cast hdiv_nat
  have hlog := Real.log_le_log (by positivity)
    (show ((2 : ℝ) ^ (Q * m)) ≤ (Nat.card (admissibleBlocks
        (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3)) (bsRectangle N (2 * m))) : ℝ) by
      exact_mod_cast hpat m hm)
  rw [Real.log_pow, Nat.cast_mul] at hlog
  have hcard : ((bsRectangle N (2 * m)).card : ℝ) = 2 * (m : ℝ) * (P : ℝ) := by
    rw [card_bsRectangle hN1 (2 * m)]; dsimp only [P]; push_cast; ring
  rw [hcard]
  have hden_pos : (0 : ℝ) < 2 * (m : ℝ) * (P : ℝ) := by positivity
  have hinv_le : 1 / (P : ℝ) ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmR_pos (by exact_mod_cast hP_ge_m)
  calc bSeq n = Real.log 2 / (2 * (M : ℝ)) - (Real.log 2 / 2) * (1 / (m : ℝ)) := by
        dsimp only [bSeq, m]; ring
    _ ≤ Real.log 2 / (2 * (M : ℝ)) - (Real.log 2 / 2) * (1 / (P : ℝ)) := by
        nlinarith
    _ = (((P : ℝ) / (M : ℝ) - 1) * (m : ℝ) * Real.log 2) / (2 * (m : ℝ) * (P : ℝ)) := by
        field_simp [hMR_pos.ne', hmR_pos.ne', hPR_pos.ne']
    _ ≤ ((Q : ℝ) * (m : ℝ) * Real.log 2) / (2 * (m : ℝ) * (P : ℝ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_ge hmR_pos.le) hlog2_pos.le)
          hden_pos.le
    _ ≤ Real.log (Nat.card (admissibleBlocks (X : Set (BaumslagSolitar 1 (N : ℤ) → Fin 3))
          (bsRectangle N (2 * m))) : ℝ) / (2 * (m : ℝ) * (P : ℝ)) :=
        div_le_div_of_nonneg_right hlog hden_pos.le

private lemma pow_two_even_mod_five : ∀ j : ℕ, 2 ^ (2 * j) % 5 = 1 ∨ 2 ^ (2 * j) % 5 = 4
  | 0 => Or.inl rfl
  | j + 1 => by
    have h : 2 ^ (2 * (j + 1)) % 5 = ((2 ^ (2 * j) % 5) * 4) % 5 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]; norm_num [Nat.mul_mod]
    rcases pow_two_even_mod_five j with h1 | h4 <;> omega

private lemma pow_two_odd_mod_five (j : ℕ) : 2 ^ (2 * j + 1) % 5 = 2 ∨ 2 ^ (2 * j + 1) % 5 = 3 := by
  have h : 2 ^ (2 * j + 1) % 5 = ((2 ^ (2 * j) % 5) * 2) % 5 := by
    rw [pow_succ]; norm_num [Nat.mul_mod]
  rcases pow_two_even_mod_five j with h1 | h4 <;> omega

private lemma log_two_div_ten_le_bs_two :
    Real.log 2 / 10 ≤ (gcsSubshift 2 3).topEntropy := by
  have heq : Real.log 2 / 10 = Real.log 2 / (2 * ((5 : ℕ) : ℝ)) := by norm_num
  rw [heq]
  refine log_two_div_two_mul_le_of_pow_le (by decide) (by decide) fun m _ ↦ ?_
  let colE (r : ℕ) : Fin 3 := if r = 0 then 0 else if r = 1 ∨ r = 3 then 1 else 2
  let colO (r : ℕ) : Fin 3 := if r = 0 ∨ r = 4 then 1 else if r = 1 then 2 else 0
  refine two_pow_div_mul_le_patternCard_of_periodic (by decide) (by decide) colE colO
    (fun r hr ↦ by dsimp only [colE, colO]; interval_cases r <;> decide)
    (fun j r hr ↦ ?_) (fun j r hr ↦ ?_) (by decide) rfl
    (fun j ↦ by rcases pow_two_odd_mod_five j with h | h <;> simp [colO, h])
    (fun j r hr h0 ↦ ?_) m
  · rw [← Nat.add_mod_mod]
    rcases pow_two_even_mod_five j with h | h <;>
      (rw [h]; dsimp only [colE]; interval_cases r <;> decide)
  · rw [← Nat.add_mod_mod]
    rcases pow_two_odd_mod_five j with h | h <;>
      (rw [h]; dsimp only [colO]; interval_cases r <;> decide)
  · rw [← Nat.add_mod_mod] at h0
    rcases pow_two_odd_mod_five j with h | h <;>
      (rw [h] at h0; dsimp only [colO]; interval_cases r <;> first | omega | rfl)

private lemma pow_even_mod_succ {N : ℕ} (hN : 1 ≤ N) : ∀ j : ℕ, N ^ (2 * j) % (N + 1) = 1
  | 0 => Nat.mod_eq_of_lt (by omega : 1 < N + 1)
  | j + 1 => by
    have hsq : N ^ 2 % (N + 1) = 1 := by
      have hid : N ^ 2 = (N + 1) * (N - 1) + 1 := by zify [hN]; ring
      rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, Nat.mul_mod, pow_even_mod_succ hN j, hsq]
    exact Nat.mod_eq_of_lt (by omega : 1 < N + 1)

private lemma pow_odd_mod_succ {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : N ^ (2 * j + 1) % (N + 1) = N := by
  rw [pow_succ, Nat.mul_mod, pow_even_mod_succ hN j, one_mul, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_self N)

/-- Sharper even-`N` three-color entropy bound for `4 ≤ N`: using period `N + 1` (since
`N ≡ -1 (mod N + 1)`), `(Real.log 2) / (2 * (N + 1)) ≤ (gcsSubshift N 3).topEntropy`. -/
theorem log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even {N : ℕ} (hN : 4 ≤ N)
    (heven : Even N) :
    Real.log 2 / (2 * ((N : ℝ) + 1)) ≤ (gcsSubshift N 3).topEntropy := by
  rcases heven with ⟨K, rfl⟩
  have hK : 2 ≤ K := by omega
  have hK0 : K ≠ 0 := by omega
  have hN1 : 1 ≤ K + K := by omega
  rw [show ((K + K : ℕ) : ℝ) + 1 = ((K + K + 1 : ℕ) : ℝ) by push_cast; ring]
  refine log_two_div_two_mul_le_of_pow_le (by omega) (by omega) fun m _ ↦ ?_
  let M := K + K + 1
  let colE (r : ℕ) : Fin 3 := if r = 0 then 0 else if r % 2 = 1 then 1 else 2
  let colO (r : ℕ) : Fin 3 :=
    if r = 0 then 1 else if r = 1 ∨ r = K + K then 0 else if r % 2 = 0 then 1 else 2
  refine two_pow_div_mul_le_patternCard_of_periodic (by omega) (by omega) colE colO
    (fun r hr ↦ ?_) (fun j r hr ↦ ?_) (fun j r hr ↦ ?_) (by simp [colO]) rfl
    (fun j ↦ ?_) (fun j r hr h0 ↦ ?_) m
  · dsimp only [colE, colO]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · by_cases hr1 : r = 1
      · subst hr1; simp
      · by_cases hrN : r = K + K
        · subst hrN; simp [hK0, show (K + K) % 2 = 0 by omega]
        · by_cases hp : r % 2 = 1
          · simp [hr0, hr1, hrN, hp]
          · have hp0 : r % 2 = 0 := by omega
            simp [hr0, hr1, hrN, hp0]
  · have hstep : (r + (K + K) ^ (2 * j)) % M = (r + 1) % M := by
      rw [Nat.add_mod, pow_even_mod_succ hN1 j, Nat.mod_add_mod]
    rw [hstep]; dsimp only [colE]
    by_cases hrN : r = K + K
    · subst hrN
      rw [show (K + K + 1) % M = 0 from Nat.mod_self M]
      simp [hK0, show (K + K) % 2 ≠ 1 by omega]
    · have hmod : (r + 1) % M = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      by_cases hr0 : r = 0
      · subst hr0; decide
      · by_cases hp : r % 2 = 1
        · have hp1 : (r + 1) % 2 ≠ 1 := by omega
          simp [hr0, hp, hp1]
        · have hp1 : (r + 1) % 2 = 1 := by omega
          simp [hr0, hp, hp1]
  · have hstep : (r + (K + K) ^ (2 * j + 1)) % M = (r + (K + K)) % M := by
      rw [Nat.add_mod, pow_odd_mod_succ hN1 j, Nat.mod_add_mod]
    rw [hstep]; dsimp only [colO]
    by_cases hr0 : r = 0
    · subst hr0
      rw [zero_add, Nat.mod_eq_of_lt (by omega : K + K < M)]
      simp [hK0]
    · have hpred : (r + (K + K)) % M = r - 1 := by
        rw [show r + (K + K) = M + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
      rw [hpred]
      by_cases hr1 : r = 1
      · subst hr1; simp
      · by_cases hr2 : r = 2
        · subst hr2; simp [show (2 : ℕ) ≠ K + K by omega]
        · by_cases hrN : r = K + K
          · subst hrN
            simp [hK0, show K + K - 1 ≠ 0 by omega, show K + K - 1 ≠ 1 by omega,
              show K + K - 1 ≠ K + K by omega, show (K + K - 1) % 2 ≠ 0 by omega]
          · have hm0 : r - 1 ≠ 0 := by omega
            have hm1 : r - 1 ≠ 1 := by omega
            have hmN : r - 1 ≠ K + K := by omega
            by_cases hp : r % 2 = 0
            · have hp' : (r - 1) % 2 ≠ 0 := by omega
              simp [hr0, hr1, hrN, hm0, hm1, hmN, hp, hp']
            · have hp' : (r - 1) % 2 = 0 := by omega
              simp [hr0, hr1, hrN, hm0, hm1, hmN, hp, hp']
  · rw [pow_odd_mod_succ hN1 j]; dsimp only [colO]
    simp [hK0]
  · have hstep : (r + (K + K) ^ (2 * j + 1)) % M = (r + (K + K)) % M := by
      rw [Nat.add_mod, pow_odd_mod_succ hN1 j, Nat.mod_add_mod]
    rw [hstep] at h0
    have hr1 : r = 1 := by
      by_cases hr0 : r = 0
      · subst hr0; rw [zero_add, Nat.mod_eq_of_lt (by omega : K + K < M)] at h0; omega
      · rw [show r + (K + K) = M + (r - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at h0
        omega
    subst hr1; rfl

/-- For every even `2 ≤ N`,
`(Real.log 2) / (2 * (2 * N + 1)) ≤ (gcsSubshift N 3).topEntropy`. -/
theorem log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even {N : ℕ} (hN : 2 ≤ N)
    (heven : Even N) :
    Real.log 2 / (2 * (2 * (N : ℝ) + 1)) ≤ (gcsSubshift N 3).topEntropy := by
  by_cases h2 : N = 2
  · subst h2; norm_num; exact log_two_div_ten_le_bs_two
  · have h4 : 4 ≤ N := by rcases heven with ⟨k, rfl⟩; omega
    refine le_trans ?_
      (log_two_div_add_one_le_topologicalEntropy_gcsSubshift_three_of_even h4 heven)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
    exact div_le_div_of_nonneg_left hlog2 (by linarith) (by linarith)

/-- For every `2 ≤ N`, the `3`-coloring subshift `gcsSubshift N 3` has strictly positive
topological entropy. -/
theorem pos_topologicalEntropy_gcsSubshift_three {N : ℕ} (hN : 2 ≤ N) :
    0 < (gcsSubshift N 3).topEntropy := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.even_or_odd N with heven | hodd
  · have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact lt_of_lt_of_le (div_pos hlog2 (by linarith))
      (log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even hN heven)
  · exact lt_of_lt_of_le (div_pos hlog2 (by norm_num))
      (half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd hN hodd)

/-- Summary topological entropy bounds and `3`-color positivity for `gcsSubshift N n` (`2 ≤ N`,
`3 ≤ n`). -/
theorem summary_gcs_entropy {N n : ℕ} (hN : 2 ≤ N) (hn : 3 ≤ n) :
    Real.log ((n : ℝ) - 2) ≤ (gcsSubshift N n).topEntropy ∧
      (gcsSubshift N n).topEntropy ≤ Real.log ((n : ℝ) - 1) ∧
      0 < (gcsSubshift N 3).topEntropy ∧
      (Odd N → Real.log 2 / 2 ≤ (gcsSubshift N 3).topEntropy) ∧
      (Even N → Real.log 2 / (2 * (2 * (N : ℝ) + 1)) ≤ (gcsSubshift N 3).topEntropy) :=
  ⟨log_sub_two_le_topologicalEntropy_gcsSubshift hN hn,
    topologicalEntropy_gcsSubshift_le_log_pred hN hn,
    pos_topologicalEntropy_gcsSubshift_three hN,
    half_log_two_le_topologicalEntropy_gcsSubshift_three_of_odd hN,
    log_two_div_le_topologicalEntropy_gcsSubshift_three_of_even hN⟩

end ThreeColorsPositiveEntropy

end Papers.arxiv_2103_04414

